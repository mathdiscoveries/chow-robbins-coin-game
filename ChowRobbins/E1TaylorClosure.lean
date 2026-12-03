/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.CrossingBarrierAndElton
public import ChowRobbins.E1TaylorCore
public import ChowRobbins.E1TaylorShard0
public import ChowRobbins.E1TaylorShard1
public import ChowRobbins.E1TaylorShard2
public import ChowRobbins.E1TaylorShard3

import Mathlib.Tactic

/-!
# Pure-Kernel Closure of the Hermite–Shepp Terminal Envelope Audit (`N₀ ≥ 95,001`)

Proves the complete soundness bridge from the zero-Mathlib `10^35`-scaled outward-rounded
Taylor-shift interval evaluator (`E1TaylorCore`) and its 28 sharded cell certificates
(`E1TaylorShard0`–`E1TaylorShard3`) to exact real polynomial bounds on `e1PolySub` (degree 55)
and `e1PolySup` (degree 56), combines exact 4-term Shepp operator bounds (`sheppPolyOp_even`,
`sheppPolyOp_odd`) with positive-endpoint Horner monotonicity and fixed-pad transfer
(`e1_fixed_pad_33_div_10000_subset`), and instantiates `gluedLowerVal_le_valAt` and
`gluedUpperVal_ge_valAt` to prove `gluedLowerVal e1PolySub m h ≤ valAt h m ≤ gluedUpperVal e1PolySup m h`
unconditionally for all `m ≥ 95,001` and `h ≤ m` (`e1_taylor_shift_envelope_n95001`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Outward Integer Floor/Ceiling Division & Interval Arithmetic Soundness -/

lemma intFloorDiv_mul_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    intFloorDiv a d * (d : ℤ) ≤ a := by
  cases a with
  | ofNat n =>
      have h0 : (0 : ℤ) ≤ Int.ofNat n := by
        change (0 : ℤ) ≤ (n : ℤ)
        omega
      have hdef : intFloorDiv (Int.ofNat n) d = ((n / d : ℕ) : ℤ) := by
        unfold intFloorDiv
        simp only [h0, ↓reduceIte]
        rfl
      rw [hdef]
      change ((n / d : ℕ) : ℤ) * (d : ℤ) ≤ (n : ℤ)
      have hmul : (n / d) * d ≤ n := Nat.div_mul_le_self n d
      exact_mod_cast hmul
  | negSucc n =>
      have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      have hlt0 : ¬ ((0 : ℤ) ≤ Int.negSucc n) := by
        rw [hns]
        omega
      have hdef : intFloorDiv (Int.negSucc n) d = -(((n / d + 1 : ℕ) : ℤ)) := by
        unfold intFloorDiv
        simp only [hlt0, ↓reduceIte]
        rfl
      rw [hdef, hns]
      have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
      have hmod : n % d < d := Nat.mod_lt n hd
      have hle : n + 1 ≤ (n / d + 1) * d := by nlinarith
      have hle_z : ((n + 1 : ℕ) : ℤ) ≤ (((n / d + 1) * d : ℕ) : ℤ) := by exact_mod_cast hle
      rw [Nat.cast_mul] at hle_z
      rw [neg_mul]
      exact neg_le_neg hle_z

lemma le_intCeilDiv_mul (a : ℤ) {d : ℕ} (hd : 0 < d) :
    a ≤ intCeilDiv a d * (d : ℤ) := by
  unfold intCeilDiv
  have h := intFloorDiv_mul_le (-a) hd
  rw [neg_mul]
  linarith

lemma intFloorDiv_le_div (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (intFloorDiv a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  have h : intFloorDiv a d * (d : ℤ) ≤ a := intFloorDiv_mul_le a hd
  have hr : ((intFloorDiv a d * (d : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_mul, Int.cast_natCast] using hr

lemma div_le_intCeilDiv (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (intCeilDiv a d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_pos]
  have h : a ≤ intCeilDiv a d * (d : ℤ) := le_intCeilDiv_mul a hd
  have hr : (a : ℝ) ≤ ((intCeilDiv a d * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_mul, Int.cast_natCast] using hr

lemma abs_le_absMaxInt {a b : ℤ} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    |x| ≤ (absMaxInt a b : ℝ) := by
  unfold absMaxInt
  split_ifs with h
  · have hr : ((-a : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [Int.cast_neg] at hr
    exact abs_le.mpr ⟨by linarith, hb⟩
  · have hlt : b < -a := by omega
    have hr : (b : ℝ) < ((-a : ℤ) : ℝ) := by exact_mod_cast hlt
    rw [Int.cast_neg] at hr
    rw [Int.cast_neg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma scaleMul_sound (m : ℤ) {d : ℕ} (hd : 0 < d) {a b : ℤ} {x : ℝ}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) :
    (scaleMulLo m d a b : ℝ) ≤ ((m : ℝ) / (d : ℝ)) * x ∧
    ((m : ℝ) / (d : ℝ)) * x ≤ (scaleMulHi m d a b : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold scaleMulLo scaleMulHi
  split_ifs with hm
  · have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : (intFloorDiv (a * m) d : ℝ) ≤ ((a * m : ℤ) : ℝ) / (d : ℝ) :=
      intFloorDiv_le_div (a * m) hd
    have h2 : ((b * m : ℤ) : ℝ) / (d : ℝ) ≤ (intCeilDiv (b * m) d : ℝ) :=
      div_le_intCeilDiv (b * m) hd
    rw [Int.cast_mul] at h1 h2
    have hmd_nn : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) := div_nonneg hm_r (le_of_lt hd_pos)
    have hlo : (a : ℝ) * (m : ℝ) / (d : ℝ) ≤ ((m : ℝ) / (d : ℝ)) * x := by
      have hrew : (a : ℝ) * (m : ℝ) / (d : ℝ) = ((m : ℝ) / (d : ℝ)) * (a : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ha hmd_nn
    have hhi : ((m : ℝ) / (d : ℝ)) * x ≤ (b : ℝ) * (m : ℝ) / (d : ℝ) := by
      have hrew : (b : ℝ) * (m : ℝ) / (d : ℝ) = ((m : ℝ) / (d : ℝ)) * (b : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hb hmd_nn
    exact ⟨le_trans h1 hlo, le_trans hhi h2⟩
  · have hm_lt : m < 0 := by omega
    have hm_r : (m : ℝ) < 0 := by exact_mod_cast hm_lt
    have h1 : (intFloorDiv (b * m) d : ℝ) ≤ ((b * m : ℤ) : ℝ) / (d : ℝ) :=
      intFloorDiv_le_div (b * m) hd
    have h2 : ((a * m : ℤ) : ℝ) / (d : ℝ) ≤ (intCeilDiv (a * m) d : ℝ) :=
      div_le_intCeilDiv (a * m) hd
    rw [Int.cast_mul] at h1 h2
    have hmd_np : (m : ℝ) / (d : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_lt hm_r) (le_of_lt hd_pos)
    have hlo : (b : ℝ) * (m : ℝ) / (d : ℝ) ≤ ((m : ℝ) / (d : ℝ)) * x := by
      have hrew : (b : ℝ) * (m : ℝ) / (d : ℝ) = ((m : ℝ) / (d : ℝ)) * (b : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonpos_left hb hmd_np
    have hhi : ((m : ℝ) / (d : ℝ)) * x ≤ (a : ℝ) * (m : ℝ) / (d : ℝ) := by
      have hrew : (a : ℝ) * (m : ℝ) / (d : ℝ) = ((m : ℝ) / (d : ℝ)) * (a : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonpos_left ha hmd_np
    exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

/-! ## 2. Real Polynomial Lists, Interval Boxes, Taylor Shift, & Horner Soundness -/

/-- Convert a list of exact integer-over-natural rational coefficients to `List ℝ`. -/
noncomputable def qpolyToReals : List (ℤ × ℕ) → List ℝ
  | [] => []
  | (num, den) :: rest => ((num : ℝ) / (den : ℝ)) :: qpolyToReals rest

/-- Horner evaluation of a real coefficient list `List ℝ` (low-to-high). -/
noncomputable def rpolyEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * rpolyEval cs x

/-- Embed a low-to-high real coefficient list into `Polynomial ℝ`. -/
noncomputable def rpolyToPoly : List ℝ → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * rpolyToPoly cs

/-- Structural non-negativity of every coefficient in `List ℝ`. -/
def RPolyNonneg : List ℝ → Prop
  | [] => True
  | c :: cs => 0 ≤ c ∧ RPolyNonneg cs

/-- Coefficient-wise `Q`-scaled integer interval bracketing of `List ℝ`. -/
def PolyInBox (Q : ℝ) : List ℤ → List ℤ → List ℝ → Prop
  | [], [], [] => True
  | a :: as, b :: bs, c :: cs =>
      (a : ℝ) ≤ Q * c ∧ Q * c ≤ (b : ℝ) ∧ PolyInBox Q as bs cs
  | _, _, _ => False

/-- Exact real mirror of `shiftMerge`: coefficients of `prev + (x₀ + u) * R(u)`. -/
noncomputable def rpolyShiftMerge (x₀ : ℝ) : ℝ → List ℝ → List ℝ
  | prev, [] => [prev]
  | prev, r :: rs => (prev + x₀ * r) :: rpolyShiftMerge x₀ r rs

/-- Exact real mirror of `taylorShift`: Taylor expansion of `p(x₀ + u)` around `x₀`. -/
noncomputable def rpolyShift (x₀ : ℝ) : List ℝ → List ℝ
  | [] => []
  | c :: cs => rpolyShiftMerge x₀ c (rpolyShift x₀ cs)

lemma rpolyToPoly_eval (cs : List ℝ) (x : ℝ) :
    (rpolyToPoly cs).eval x = rpolyEval cs x := by
  induction cs with
  | nil => simp [rpolyToPoly, rpolyEval]
  | cons c cs ih => simp [rpolyToPoly, rpolyEval, ih]

lemma rpolyEval_shiftMerge (x₀ : ℝ) (u : ℝ) :
    ∀ (prev : ℝ) (rs : List ℝ),
      rpolyEval (rpolyShiftMerge x₀ prev rs) u = prev + (x₀ + u) * rpolyEval rs u
  | prev, [] => by simp [rpolyShiftMerge, rpolyEval]
  | prev, r :: rs => by
      simp only [rpolyShiftMerge, rpolyEval, rpolyEval_shiftMerge x₀ u r rs]
      ring

lemma rpolyEval_shift (x₀ u : ℝ) :
    ∀ cs : List ℝ, rpolyEval (rpolyShift x₀ cs) u = rpolyEval cs (x₀ + u)
  | [] => by simp [rpolyShift, rpolyEval]
  | c :: cs => by
      simp only [rpolyShift, rpolyEval_shiftMerge, rpolyEval_shift x₀ u cs, rpolyEval]

lemma polyInBox_shiftMerge (Q : ℝ) (m : ℤ) {d : ℕ} (hd : 0 < d) :
    ∀ (prevLo prevHi : ℤ) (prev : ℝ) (rLo rHi : List ℤ) (rs : List ℝ),
      (prevLo : ℝ) ≤ Q * prev → Q * prev ≤ (prevHi : ℝ) →
      PolyInBox Q rLo rHi rs →
      PolyInBox Q (shiftMerge m d prevLo prevHi rLo rHi).1
        (shiftMerge m d prevLo prevHi rLo rHi).2
        (rpolyShiftMerge ((m : ℝ) / (d : ℝ)) prev rs)
  | _, _, _, [], [], [], hLo, hHi, _ => ⟨hLo, hHi, trivial⟩
  | prevLo, prevHi, prev, a :: as, b :: bs, r :: rs, hLo, hHi, ⟨ha, hb, hrest⟩ => by
      simp only [shiftMerge, rpolyShiftMerge, PolyInBox]
      have hsm := scaleMul_sound m hd ha hb
      have hmul_eq : ((m : ℝ) / (d : ℝ)) * (Q * r) = Q * (((m : ℝ) / (d : ℝ)) * r) := by ring
      rw [hmul_eq] at hsm
      have ih := polyInBox_shiftMerge Q m hd a b r as bs rs ha hb hrest
      refine ⟨?_, ?_, ih⟩
      · rw [Int.cast_add, mul_add]
        linarith [hLo, hsm.1]
      · rw [Int.cast_add, mul_add]
        linarith [hHi, hsm.2]
  | _, _, _, [], _ :: _, _, _, _, hBox => False.elim hBox
  | _, _, _, _ :: _, [], _, _, _, hBox => False.elim hBox
  | _, _, _, [], [], _ :: _, _, _, hBox => False.elim hBox
  | _, _, _, _ :: _, _ :: _, [], _, _, hBox => False.elim hBox

lemma polyInBox_taylorShift (Q : ℝ) (m : ℤ) {d : ℕ} (hd : 0 < d) :
    ∀ (lo hi : List ℤ) (cs : List ℝ),
      PolyInBox Q lo hi cs →
      PolyInBox Q (taylorShift m d lo hi).1 (taylorShift m d lo hi).2
        (rpolyShift ((m : ℝ) / (d : ℝ)) cs)
  | [], [], [], _ => trivial
  | cLo :: loRest, cHi :: hiRest, c :: cs, ⟨hLo, hHi, hrest⟩ => by
      simp only [taylorShift, rpolyShift]
      exact polyInBox_shiftMerge Q m hd cLo cHi c
        (taylorShift m d loRest hiRest).1 (taylorShift m d loRest hiRest).2
        (rpolyShift ((m : ℝ) / (d : ℝ)) cs)
        hLo hHi (polyInBox_taylorShift Q m hd loRest hiRest cs hrest)
  | [], _ :: _, _, hBox => False.elim hBox
  | _ :: _, [], _, hBox => False.elim hBox
  | [], [], _ :: _, hBox => False.elim hBox
  | _ :: _, _ :: _, [], hBox => False.elim hBox

lemma abs_rpolyEval_le_remBound
    (Q : ℝ) (hQ : 0 < Q) (rNum rDen : ℕ) (hrDen : 0 < rDen) :
    ∀ (pNum pDen : ℕ) (_hpDen : 0 < pDen) (lo hi : List ℤ) (cs : List ℝ),
      PolyInBox Q lo hi cs →
      ∀ u : ℝ, |u| ≤ (rNum : ℝ) / (rDen : ℝ) →
        Q * (((pNum : ℝ) / (pDen : ℝ)) * |rpolyEval cs u|) ≤
          (remBound rNum rDen pNum pDen lo hi : ℝ)
  | _, _, _, [], [], [], _, _, _ => by
      simp [rpolyEval, remBound]
  | pNum, pDen, hpDen, a :: as, b :: bs, c :: cs, ⟨ha, hb, hrest⟩, u, hu => by
      simp only [rpolyEval, remBound, Int.cast_add]
      have hpDen_pos : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
      have hp_nn : (0 : ℝ) ≤ (pNum : ℝ) / (pDen : ℝ) := by positivity
      have htri : |c + u * rpolyEval cs u| ≤ |c| + |u| * |rpolyEval cs u| := by
        calc |c + u * rpolyEval cs u|
            ≤ |c| + |u * rpolyEval cs u| := abs_add_le c (u * rpolyEval cs u)
          _ = |c| + |u| * |rpolyEval cs u| := by rw [abs_mul]
      have hstep : |c| + |u| * |rpolyEval cs u| ≤
          |c| + ((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u| := by
        have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg (rpolyEval cs u))
        linarith
      have hhead : Q * (((pNum : ℝ) / (pDen : ℝ)) * |c|) ≤
          (intCeilDiv (absMaxInt a b * (pNum : ℤ)) pDen : ℝ) := by
        have habs : |Q * c| ≤ (absMaxInt a b : ℝ) := abs_le_absMaxInt ha hb
        rw [abs_mul, abs_of_pos hQ] at habs
        have hdiv : ((absMaxInt a b * (pNum : ℤ) : ℤ) : ℝ) / (pDen : ℝ) ≤
            (intCeilDiv (absMaxInt a b * (pNum : ℤ)) pDen : ℝ) :=
          div_le_intCeilDiv (absMaxInt a b * (pNum : ℤ)) hpDen
        rw [Int.cast_mul, Int.cast_natCast] at hdiv
        have hmul : Q * (((pNum : ℝ) / (pDen : ℝ)) * |c|) ≤
            (absMaxInt a b : ℝ) * (pNum : ℝ) / (pDen : ℝ) := by
          have hrew : Q * (((pNum : ℝ) / (pDen : ℝ)) * |c|) =
              (Q * |c|) * (pNum : ℝ) / (pDen : ℝ) := by ring
          rw [hrew]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg pNum)) (le_of_lt hpDen_pos)
        exact le_trans hmul hdiv
      have htail := abs_rpolyEval_le_remBound Q hQ rNum rDen hrDen
        (pNum * rNum) (pDen * rDen) (Nat.mul_pos hpDen hrDen) as bs cs hrest u hu
      have htail_rew :
          Q * (((pNum : ℝ) / (pDen : ℝ)) * (((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u|)) =
            Q * ((((pNum * rNum : ℕ) : ℝ) / ((pDen * rDen : ℕ) : ℝ)) * |rpolyEval cs u|) := by
        push_cast
        ring
      have hcomb : Q * (((pNum : ℝ) / (pDen : ℝ)) * |c + u * rpolyEval cs u|) ≤
          Q * (((pNum : ℝ) / (pDen : ℝ)) * |c|) +
            Q * (((pNum : ℝ) / (pDen : ℝ)) * (((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u|)) := by
        have hle1 : |c + u * rpolyEval cs u| ≤
            |c| + ((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u| := le_trans htri hstep
        have hle2 := mul_le_mul_of_nonneg_left hle1 (mul_nonneg (le_of_lt hQ) hp_nn)
        calc Q * (((pNum : ℝ) / (pDen : ℝ)) * |c + u * rpolyEval cs u|)
            = Q * ((pNum : ℝ) / (pDen : ℝ)) * |c + u * rpolyEval cs u| := by ring
          _ ≤ Q * ((pNum : ℝ) / (pDen : ℝ)) *
                (|c| + ((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u|) := hle2
          _ = Q * (((pNum : ℝ) / (pDen : ℝ)) * |c|) +
                Q * (((pNum : ℝ) / (pDen : ℝ)) * (((rNum : ℝ) / (rDen : ℝ)) * |rpolyEval cs u|)) := by
              ring
      rw [htail_rew] at hcomb
      linarith
  | _, _, _, [], _ :: _, _, hBox, _, _ => False.elim hBox
  | _, _, _, _ :: _, [], _, hBox, _, _ => False.elim hBox
  | _, _, _, [], [], _ :: _, hBox, _, _ => False.elim hBox
  | _, _, _, _ :: _, _ :: _, [], hBox, _, _ => False.elim hBox

lemma cellBounds_sound
    (Q : ℝ) (hQ : 0 < Q) (m : ℤ) {d rNum rDen : ℕ} (hd : 0 < d) (hrDen : 0 < rDen)
    (lo hi : List ℤ) (cs : List ℝ) (hBox : PolyInBox Q lo hi cs)
    (z : ℝ) (hz : |z - (m : ℝ) / (d : ℝ)| ≤ (rNum : ℝ) / (rDen : ℝ)) :
    ((cellBounds m d rNum rDen lo hi).1 : ℝ) ≤ Q * rpolyEval cs z ∧
    Q * rpolyEval cs z ≤ ((cellBounds m d rNum rDen lo hi).2 : ℝ) := by
  set u : ℝ := z - (m : ℝ) / (d : ℝ)
  have hz_eq : z = (m : ℝ) / (d : ℝ) + u := by dsimp only [u]; ring
  have hshift_eval : rpolyEval cs z = rpolyEval (rpolyShift ((m : ℝ) / (d : ℝ)) cs) u := by
    rw [hz_eq, ← rpolyEval_shift]
  have hshift_box := polyInBox_taylorShift Q m hd lo hi cs hBox
  unfold cellBounds
  dsimp only
  generalize taylorShift m d lo hi = shifted at hshift_box ⊢
  rcases shifted with ⟨sLo, sHi⟩
  dsimp only at hshift_box ⊢
  cases sLo with
  | nil =>
      cases sHi with
      | nil =>
          cases hsr : rpolyShift ((m : ℝ) / (d : ℝ)) cs with
          | nil =>
              rw [hshift_eval, hsr]
              simp [rpolyEval]
          | cons _ _ =>
              rw [hsr] at hshift_box
              exact False.elim hshift_box
      | cons _ _ =>
          cases hsr : rpolyShift ((m : ℝ) / (d : ℝ)) cs <;> rw [hsr] at hshift_box <;>
            exact False.elim hshift_box
  | cons vLo tailLo =>
      cases sHi with
      | nil =>
          cases hsr : rpolyShift ((m : ℝ) / (d : ℝ)) cs <;> rw [hsr] at hshift_box <;>
            exact False.elim hshift_box
      | cons vHi tailHi =>
          cases hsr : rpolyShift ((m : ℝ) / (d : ℝ)) cs with
          | nil =>
              rw [hsr] at hshift_box
              exact False.elim hshift_box
          | cons v0 tailR =>
              rw [hsr] at hshift_box
              rcases hshift_box with ⟨hvLo, hvHi, htailBox⟩
              have hrem := abs_rpolyEval_le_remBound Q hQ rNum rDen hrDen rNum rDen hrDen
                tailLo tailHi tailR htailBox u hz
              have hu_mul : Q * |u * rpolyEval tailR u| ≤
                  (remBound rNum rDen rNum rDen tailLo tailHi : ℝ) := by
                rw [abs_mul]
                have hle := mul_le_mul_of_nonneg_right hz (abs_nonneg (rpolyEval tailR u))
                have hleQ := mul_le_mul_of_nonneg_left hle (le_of_lt hQ)
                exact le_trans hleQ hrem
              have habs_u := abs_le.mp (show |Q * (u * rpolyEval tailR u)| ≤
                  (remBound rNum rDen rNum rDen tailLo tailHi : ℝ) by
                rw [abs_mul, abs_of_pos hQ]
                exact hu_mul)
              rw [hshift_eval, hsr]
              simp only [rpolyEval, Int.cast_sub, Int.cast_add, mul_add]
              exact ⟨by linarith [hvLo, habs_u.1], by linarith [hvHi, habs_u.2]⟩

lemma rpolyEval_mono_nonneg :
    ∀ (cs : List ℝ), RPolyNonneg cs →
      ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
        0 ≤ rpolyEval cs x ∧ rpolyEval cs x ≤ rpolyEval cs y
  | [], _, _, _, _, _ => by simp [rpolyEval]
  | c :: cs, ⟨hc, hrest⟩, x, y, hx, hxy => by
      have ih := rpolyEval_mono_nonneg cs hrest hx hxy
      simp only [rpolyEval]
      have hy : 0 ≤ y := le_trans hx hxy
      refine ⟨by nlinarith [ih.1], ?_⟩
      nlinarith [ih.1, ih.2]

lemma pointUpperHorner_sound
    (Q : ℝ) (hQ : 0 < Q) (yNum : ℕ) {yDen : ℕ} (hyDen : 0 < yDen) :
    ∀ (lo hi : List ℤ) (cs : List ℝ),
      PolyInBox Q lo hi cs → RPolyNonneg cs →
      0 ≤ rpolyEval cs ((yNum : ℝ) / (yDen : ℝ)) ∧
      Q * rpolyEval cs ((yNum : ℝ) / (yDen : ℝ)) ≤
        (pointUpperHorner yNum yDen hi : ℝ)
  | [], [], [], _, _ => by simp [rpolyEval, pointUpperHorner]
  | _ :: as, b :: bs, c :: cs, ⟨_, hb, hrest⟩, ⟨hc, hnn⟩ => by
      have ih := pointUpperHorner_sound Q hQ yNum hyDen as bs cs hrest hnn
      have hy_nn : (0 : ℝ) ≤ (yNum : ℝ) / (yDen : ℝ) := by positivity
      have heval_nn :
          0 ≤ c + ((yNum : ℝ) / (yDen : ℝ)) * rpolyEval cs ((yNum : ℝ) / (yDen : ℝ)) :=
        add_nonneg hc (mul_nonneg hy_nn ih.1)
      refine ⟨heval_nn, ?_⟩
      simp only [rpolyEval, pointUpperHorner, Int.cast_add, mul_add]
      have hdiv : ((pointUpperHorner yNum yDen bs * (yNum : ℤ) : ℤ) : ℝ) / (yDen : ℝ) ≤
          (intCeilDiv (pointUpperHorner yNum yDen bs * (yNum : ℤ)) yDen : ℝ) :=
        div_le_intCeilDiv (pointUpperHorner yNum yDen bs * (yNum : ℤ)) hyDen
      rw [Int.cast_mul, Int.cast_natCast] at hdiv
      have hmul : Q * (((yNum : ℝ) / (yDen : ℝ)) * rpolyEval cs ((yNum : ℝ) / (yDen : ℝ))) ≤
          (pointUpperHorner yNum yDen bs : ℝ) * (yNum : ℝ) / (yDen : ℝ) := by
        have hrew : Q * (((yNum : ℝ) / (yDen : ℝ)) * rpolyEval cs ((yNum : ℝ) / (yDen : ℝ))) =
            ((yNum : ℝ) / (yDen : ℝ)) * (Q * rpolyEval cs ((yNum : ℝ) / (yDen : ℝ))) := by ring
        have hrew2 : (pointUpperHorner yNum yDen bs : ℝ) * (yNum : ℝ) / (yDen : ℝ) =
            ((yNum : ℝ) / (yDen : ℝ)) * (pointUpperHorner yNum yDen bs : ℝ) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_left ih.2 hy_nn
      linarith [hb, le_trans hmul hdiv]
  | [], _ :: _, _, hBox, _ => False.elim hBox
  | _ :: _, [], _, hBox, _ => False.elim hBox
  | [], [], _ :: _, hBox, _ => False.elim hBox
  | _ :: _, _ :: _, [], hBox, _ => False.elim hBox

lemma qpolyAllPosDen_polyInBox (Q : ℕ) (qs : List (ℤ × ℕ))
    (h : qpolyAllPosDen qs = true) :
    PolyInBox (Q : ℝ) (qpolyBoxLo Q qs) (qpolyBoxHi Q qs) (qpolyToReals qs) := by
  induction qs with
  | nil => trivial
  | cons nd rest ih =>
      rcases nd with ⟨num, den⟩
      simp only [qpolyAllPosDen, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [qpolyBoxLo, qpolyBoxHi, qpolyToReals, PolyInBox]
      have hlo := intFloorDiv_le_div ((Q : ℤ) * num) h.1
      have hhi := div_le_intCeilDiv ((Q : ℤ) * num) h.1
      rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc] at hlo hhi
      exact ⟨hlo, hhi, ih h.2⟩

lemma qpolyAllNonneg_props (qs : List (ℤ × ℕ)) (h : qpolyAllNonneg qs = true) :
    qpolyAllPosDen qs = true ∧ RPolyNonneg (qpolyToReals qs) := by
  induction qs with
  | nil => exact ⟨rfl, trivial⟩
  | cons nd rest ih =>
      rcases nd with ⟨num, den⟩
      simp only [qpolyAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih h.2 with ⟨hpos, hnn⟩
      refine ⟨?_, ?_, hnn⟩
      · simp [qpolyAllPosDen, h.1.2, hpos]
      · have hnum : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast h.1.1
        have hden : (0 : ℝ) ≤ (den : ℝ) := Nat.cast_nonneg den
        exact div_nonneg hnum hden

/-! ## 3. Exact Symbolic Bridge to `e1PolySup`, `e1PolySub`, Derivatives, & Operators -/

lemma dfactNat_eq_doubleFactorial : ∀ n : ℕ, dfactNat n = n.doubleFactorial
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [dfactNat, Nat.doubleFactorial_add_two, dfactNat_eq_doubleFactorial n]

noncomputable def rpolyDerivAux : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: cs => (((k + 1 : ℕ) : ℝ) * c) :: rpolyDerivAux (k + 1) cs

noncomputable def rpolyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: cs => rpolyDerivAux 0 cs

noncomputable def rpolyScaleIdx (f : ℕ → ℝ) : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: cs => (f k * c) :: rpolyScaleIdx f (k + 1) cs

lemma rpolyToPoly_derivAux_succ (k : ℕ) (cs : List ℝ) :
    rpolyToPoly (rpolyDerivAux (k + 1) cs) =
      rpolyToPoly cs + rpolyToPoly (rpolyDerivAux k cs) := by
  induction cs generalizing k with
  | nil => simp [rpolyDerivAux, rpolyToPoly]
  | cons c cs ih =>
      simp only [rpolyDerivAux, rpolyToPoly, ih (k + 1)]
      have hc : Polynomial.C (((k + 1 + 1 : ℕ) : ℝ) * c) =
          Polynomial.C c + Polynomial.C (((k + 1 : ℕ) : ℝ) * c) := by
        rw [← Polynomial.C_add]
        congr 1
        push_cast
        ring
      rw [hc]
      ring

lemma rpolyToPoly_deriv (cs : List ℝ) :
    Polynomial.derivative (rpolyToPoly cs) = rpolyToPoly (rpolyDeriv cs) := by
  induction cs with
  | nil => simp [rpolyToPoly, rpolyDeriv]
  | cons c cs ih =>
      simp only [rpolyToPoly, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, ih]
      cases cs with
      | nil => simp [rpolyDeriv, rpolyDerivAux, rpolyToPoly]
      | cons c1 cs' =>
          simp only [rpolyDeriv, rpolyDerivAux, rpolyToPoly, rpolyToPoly_derivAux_succ 0 cs']
          simp only [Nat.zero_add, Nat.cast_one, one_mul]
          ring

lemma qpolyToReals_derivAux (k : ℕ) (qs : List (ℤ × ℕ)) :
    qpolyToReals (qpolyDerivAux k qs) = rpolyDerivAux k (qpolyToReals qs) := by
  induction qs generalizing k with
  | nil => rfl
  | cons nd rest ih =>
      rcases nd with ⟨num, den⟩
      simp only [qpolyDerivAux, qpolyToReals, rpolyDerivAux, ih (k + 1)]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
      ring

lemma qpolyToReals_deriv (qs : List (ℤ × ℕ)) :
    qpolyToReals (qpolyDeriv qs) = rpolyDeriv (qpolyToReals qs) := by
  cases qs with
  | nil => rfl
  | cons _ rest => exact qpolyToReals_derivAux 0 rest

lemma rpolyToPoly_qpolyDeriv (qs : List (ℤ × ℕ)) :
    Polynomial.derivative (rpolyToPoly (qpolyToReals qs)) =
      rpolyToPoly (qpolyToReals (qpolyDeriv qs)) := by
  rw [rpolyToPoly_deriv, qpolyToReals_deriv]

lemma rpolyScaleIdx_shift (f : ℕ → ℝ) (k d : ℕ) (cs : List ℝ) :
    rpolyScaleIdx f (k + d) cs = rpolyScaleIdx (fun n => f (n + d)) k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
      simp only [rpolyScaleIdx]
      have hstep : k + d + 1 = (k + 1) + d := by omega
      rw [hstep, ih (k + 1)]

lemma rpolyScaleIdx_comp (f g : ℕ → ℝ) (k : ℕ) (cs : List ℝ) :
    rpolyScaleIdx f k (rpolyScaleIdx g k cs) = rpolyScaleIdx (fun n => f n * g n) k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp only [rpolyScaleIdx, ih (k + 1), mul_assoc]

lemma rpolyDerivAux_eq_scaleIdx (k : ℕ) (cs : List ℝ) :
    rpolyDerivAux k cs = rpolyScaleIdx (fun n => ((n + 1 : ℕ) : ℝ)) k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [rpolyDerivAux, rpolyScaleIdx, ih (k + 1)]

lemma rpolyEval_scaleIdx_add (f g : ℕ → ℝ) (k : ℕ) (cs : List ℝ) (x : ℝ) :
    rpolyEval (rpolyScaleIdx (fun n => f n + g n) k cs) x =
      rpolyEval (rpolyScaleIdx f k cs) x + rpolyEval (rpolyScaleIdx g k cs) x := by
  induction cs generalizing k with
  | nil => simp [rpolyScaleIdx, rpolyEval]
  | cons c cs ih =>
      simp only [rpolyScaleIdx, rpolyEval, ih (k + 1)]
      ring

lemma rpolyEval_scaleIdx_const (a : ℝ) (k : ℕ) (cs : List ℝ) (x : ℝ) :
    rpolyEval (rpolyScaleIdx (fun _ => a) k cs) x = a * rpolyEval cs x := by
  induction cs generalizing k with
  | nil => simp [rpolyScaleIdx, rpolyEval]
  | cons c cs ih =>
      simp only [rpolyScaleIdx, rpolyEval, ih (k + 1)]
      ring

lemma rpolyScaleIdx_one (f : ℕ → ℝ) (cs : List ℝ) :
    rpolyScaleIdx f 1 cs = rpolyScaleIdx (fun n => f (n + 1)) 0 cs :=
  rpolyScaleIdx_shift f 0 1 cs

lemma rpolyScaleIdx_two (f : ℕ → ℝ) (cs : List ℝ) :
    rpolyScaleIdx f 2 cs = rpolyScaleIdx (fun n => f (n + 2)) 0 cs :=
  rpolyScaleIdx_shift f 0 2 cs

lemma rpolyEval_scaleIdx_nat (cs : List ℝ) (x : ℝ) :
    rpolyEval (rpolyScaleIdx (fun n => (n : ℝ)) 0 cs) x = x * rpolyEval (rpolyDeriv cs) x := by
  cases cs with
  | nil => simp [rpolyScaleIdx, rpolyDeriv, rpolyEval]
  | cons c cs' =>
      simp only [rpolyScaleIdx, rpolyDeriv, rpolyEval, Nat.zero_add,
        Nat.cast_zero, zero_mul, zero_add]
      rw [rpolyScaleIdx_one (fun n => (n : ℝ)) cs', rpolyDerivAux_eq_scaleIdx 0 cs']

lemma rpolyEval_scaleIdx_mul_pred (cs : List ℝ) (x : ℝ) :
    rpolyEval (rpolyScaleIdx (fun n => (n : ℝ) * ((n : ℝ) - 1)) 0 cs) x =
      x ^ 2 * rpolyEval (rpolyDeriv (rpolyDeriv cs)) x := by
  cases cs with
  | nil => simp [rpolyScaleIdx, rpolyDeriv, rpolyEval]
  | cons c0 cs1 =>
      cases cs1 with
      | nil => simp [rpolyScaleIdx, rpolyDeriv, rpolyDerivAux, rpolyEval]
      | cons c1 cs2 =>
          simp only [rpolyScaleIdx, rpolyDeriv, rpolyDerivAux, rpolyEval,
            Nat.zero_add, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
          rw [show (1 + 1 : ℕ) = 2 by rfl,
              rpolyScaleIdx_two (fun n => (n : ℝ) * ((n : ℝ) - 1)) cs2]
          rw [rpolyDerivAux_eq_scaleIdx 1 cs2, rpolyDerivAux_eq_scaleIdx 0,
              rpolyScaleIdx_one (fun n => ((n + 1 : ℕ) : ℝ)) cs2, rpolyScaleIdx_comp]
          have hfn : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
              (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ)) := by
            funext n
            push_cast
            ring
          rw [hfn]
          ring

lemma qpolyToReals_timeAux (k : ℕ) (qs : List (ℤ × ℕ)) :
    qpolyToReals (qpolyTimeAux k qs) =
      rpolyScaleIdx (fun n => ((n * n + 4 * n + 3 : ℕ) : ℝ)) k (qpolyToReals qs) := by
  induction qs generalizing k with
  | nil => rfl
  | cons nd rest ih =>
      rcases nd with ⟨num, den⟩
      simp only [qpolyTimeAux, qpolyToReals, rpolyScaleIdx, ih (k + 1)]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
      ring

lemma qpolyToReals_shiftAux (k : ℕ) (qs : List (ℤ × ℕ)) :
    qpolyToReals (qpolyShiftAux k qs) =
      rpolyScaleIdx (fun n => ((n + 3 : ℕ) : ℝ)) k (qpolyToReals qs) := by
  induction qs generalizing k with
  | nil => rfl
  | cons nd rest ih =>
      rcases nd with ⟨num, den⟩
      simp only [qpolyShiftAux, qpolyToReals, rpolyScaleIdx, ih (k + 1)]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
      ring

lemma rpolyEval_qpolyTime (qs : List (ℤ × ℕ)) (z : ℝ) :
    rpolyEval (qpolyToReals (qpolyTime qs)) z =
      3 * (rpolyToPoly (qpolyToReals qs)).eval z +
        5 * z * (Polynomial.derivative (rpolyToPoly (qpolyToReals qs))).eval z +
        z ^ 2 * (Polynomial.derivative^[2] (rpolyToPoly (qpolyToReals qs))).eval z := by
  set cs := qpolyToReals qs
  have h1 : (rpolyToPoly cs).eval z = rpolyEval cs z := rpolyToPoly_eval cs z
  have h2 : (Polynomial.derivative (rpolyToPoly cs)).eval z = rpolyEval (rpolyDeriv cs) z := by
    rw [rpolyToPoly_deriv, rpolyToPoly_eval]
  have h3 : (Polynomial.derivative^[2] (rpolyToPoly cs)).eval z =
      rpolyEval (rpolyDeriv (rpolyDeriv cs)) z := by
    change (Polynomial.derivative (Polynomial.derivative (rpolyToPoly cs))).eval z = _
    rw [rpolyToPoly_deriv, rpolyToPoly_deriv, rpolyToPoly_eval]
  rw [h1, h2, h3]
  unfold qpolyTime
  rw [qpolyToReals_timeAux 0 qs]
  change rpolyEval (rpolyScaleIdx (fun n => ((n * n + 4 * n + 3 : ℕ) : ℝ)) 0 cs) z = _
  have hsplit : (fun n : ℕ => ((n * n + 4 * n + 3 : ℕ) : ℝ)) =
      (fun n : ℕ => (3 : ℝ) + ((5 : ℝ) * (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1))) := by
    funext n
    push_cast
    ring
  rw [hsplit, rpolyEval_scaleIdx_add, rpolyEval_scaleIdx_add, rpolyEval_scaleIdx_const]
  have h5 : rpolyScaleIdx (fun n : ℕ => (5 : ℝ) * (n : ℝ)) 0 cs =
      rpolyScaleIdx (fun _ => (5 : ℝ)) 0 (rpolyScaleIdx (fun n => (n : ℝ)) 0 cs) := by
    rw [rpolyScaleIdx_comp]
  rw [h5, rpolyEval_scaleIdx_const, rpolyEval_scaleIdx_nat, rpolyEval_scaleIdx_mul_pred]
  ring

lemma rpolyEval_qpolyShift (qs : List (ℤ × ℕ)) (z : ℝ) :
    rpolyEval (qpolyToReals (qpolyShift qs)) z =
      3 * (Polynomial.derivative^[2] (rpolyToPoly (qpolyToReals qs))).eval z +
        z * (Polynomial.derivative^[3] (rpolyToPoly (qpolyToReals qs))).eval z := by
  set cs := qpolyToReals qs
  set q := rpolyDeriv (rpolyDeriv cs)
  have hq_eq : qpolyToReals (qpolyDeriv (qpolyDeriv qs)) = q := by
    dsimp only [q, cs]
    rw [qpolyToReals_deriv, qpolyToReals_deriv]
  have h2 : (Polynomial.derivative^[2] (rpolyToPoly cs)).eval z = rpolyEval q z := by
    change (Polynomial.derivative (Polynomial.derivative (rpolyToPoly cs))).eval z = _
    rw [rpolyToPoly_deriv, rpolyToPoly_deriv, rpolyToPoly_eval]
  have h3 : (Polynomial.derivative^[3] (rpolyToPoly cs)).eval z = rpolyEval (rpolyDeriv q) z := by
    change (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (rpolyToPoly cs)))).eval z = _
    rw [rpolyToPoly_deriv, rpolyToPoly_deriv, rpolyToPoly_deriv, rpolyToPoly_eval]
  rw [h2, h3]
  unfold qpolyShift
  rw [qpolyToReals_shiftAux 0, hq_eq]
  have hsplit : (fun n : ℕ => ((n + 3 : ℕ) : ℝ)) = (fun n : ℕ => (3 : ℝ) + (n : ℝ)) := by
    funext n
    push_cast
    ring
  rw [hsplit, rpolyEval_scaleIdx_add, rpolyEval_scaleIdx_const, rpolyEval_scaleIdx_nat]

lemma rpolyEval_qpolySubX {c0 : ℤ × ℕ} {n1 : ℤ} {d1 : ℕ} {rest : List (ℤ × ℕ)}
    (hd1 : 0 < d1) (z : ℝ) :
    rpolyEval (qpolyToReals (qpolySubX (c0 :: (n1, d1) :: rest))) z =
      rpolyEval (qpolyToReals (c0 :: (n1, d1) :: rest)) z - z := by
  rcases c0 with ⟨n0, d0⟩
  simp only [qpolySubX, qpolyToReals, rpolyEval]
  have hd1_ne : (d1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d1 ≠ 0)
  have hsub : ((n1 - (d1 : ℤ) : ℤ) : ℝ) / (d1 : ℝ) = (n1 : ℝ) / (d1 : ℝ) - 1 := by
    rw [Int.cast_sub, Int.cast_natCast, sub_div, div_self hd1_ne]
  rw [hsub]
  ring

lemma poly_sum_range_succ_front (f : ℕ → Polynomial ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

lemma poly_sum_range_two_mul_succ (g : ℕ → Polynomial ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), g i =
      (∑ j ∈ Finset.range (m + 1), g (2 * j)) + ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun j => g (2 * j)) (m + 1),
          Finset.sum_range_succ (fun j => g (2 * j + 1)) m]
      have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h1]
      ring

lemma poly_sum_range_two_mul (g : ℕ → Polynomial ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i =
      (∑ j ∈ Finset.range m, g (2 * j)) + ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun j => g (2 * j)) m,
          Finset.sum_range_succ (fun j => g (2 * j + 1)) m]
      ring

lemma rpolyToPoly_qpolyFromFnAux (f : ℕ → ℤ × ℕ) (k n : ℕ) :
    rpolyToPoly (qpolyToReals (qpolyFromFnAux f k n)) =
      ∑ i ∈ Finset.range n,
        Polynomial.C (((f (k + i)).1 : ℝ) / ((f (k + i)).2 : ℝ)) * Polynomial.X ^ i := by
  induction n generalizing k with
  | zero => simp [qpolyFromFnAux, qpolyToReals, rpolyToPoly]
  | succ n ih =>
      rw [poly_sum_range_succ_front]
      simp only [qpolyFromFnAux, qpolyToReals, rpolyToPoly, ih (k + 1),
        Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + (i + 1) = k + 1 + i by omega, pow_succ']
      ring

lemma e1PolySup_eq_rpolyToPoly :
    e1PolySup = rpolyToPoly (qpolyToReals e1SupCoeffs) := by
  unfold e1SupCoeffs
  rw [rpolyToPoly_qpolyFromFnAux]
  simp only [Nat.zero_add]
  rw [show (57 : ℕ) = 2 * 28 + 1 by rfl, poly_sum_range_two_mul_succ]
  have hodd :
      ∑ j ∈ Finset.range 28,
        Polynomial.C (((e1SupCoeffAt (2 * j + 1)).1 : ℝ) / ((e1SupCoeffAt (2 * j + 1)).2 : ℝ)) *
          Polynomial.X ^ (2 * j + 1) =
        Polynomial.C (2946 / 10000 : ℝ) * sheppOddPoly 27 := by
    unfold sheppOddPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 28 := Finset.mem_range.mp hj
    have hcoeff : e1SupCoeffAt (2 * j + 1) = (2946, 10000 * dfactNat (2 * j + 1)) := by
      have h1 : ¬ (2 * j + 1 = 0) := by omega
      have h2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
      have h3 : 2 * j + 1 ≤ 55 := by omega
      unfold e1SupCoeffAt
      simp only [h1, h2, h3, ↓reduceIte]
    rw [hcoeff, dfactNat_eq_doubleFactorial]
    dsimp only
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hne : ((2 * j + 1).doubleFactorial : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * j + 1))
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
    have hrew : (2946 / 10000 : ℝ) * (1 / ((2 * j + 1).doubleFactorial : ℝ)) *
        (10000 * ((2 * j + 1).doubleFactorial : ℝ)) =
      2946 * (((2 * j + 1).doubleFactorial : ℝ) / ((2 * j + 1).doubleFactorial : ℝ)) := by
      ring
    rw [hrew, div_self hne, mul_one]
  have heven :
      ∑ j ∈ Finset.range 29,
        Polynomial.C (((e1SupCoeffAt (2 * j)).1 : ℝ) / ((e1SupCoeffAt (2 * j)).2 : ℝ)) *
          Polynomial.X ^ (2 * j) =
        Polynomial.C (3692 / 10000 : ℝ) * sheppEvenPoly 28 +
        Polynomial.C (25 / 10000 : ℝ) * sheppEvenPoly 6 +
        Polynomial.C (8 / 10000 : ℝ) := by
    rw [show (29 : ℕ) = 7 + 22 by rfl, Finset.sum_range_add]
    unfold sheppEvenPoly
    rw [show (28 + 1 : ℕ) = 7 + 22 by rfl, show (6 + 1 : ℕ) = 7 by rfl,
        Finset.sum_range_add, mul_add]
    have htail :
        ∑ i ∈ Finset.range 22,
          Polynomial.C (((e1SupCoeffAt (2 * (7 + i))).1 : ℝ) /
            ((e1SupCoeffAt (2 * (7 + i))).2 : ℝ)) * Polynomial.X ^ (2 * (7 + i)) =
          Polynomial.C (3692 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 22,
              Polynomial.C (1 / ((2 * (7 + i)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (7 + i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < 22 := Finset.mem_range.mp hi
      have hcoeff : e1SupCoeffAt (2 * (7 + i)) = (3692, 10000 * dfactNat (2 * (7 + i))) := by
        unfold e1SupCoeffAt
        split_ifs <;> first | rfl | omega
      rw [hcoeff, dfactNat_eq_doubleFactorial]
      dsimp only
      rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2
      have hne : ((2 * (7 + i)).doubleFactorial : ℝ) ≠ 0 :=
        ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * (7 + i)))
      push_cast
      rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
      have hrew : (3692 / 10000 : ℝ) * (1 / ((2 * (7 + i)).doubleFactorial : ℝ)) *
          (10000 * ((2 * (7 + i)).doubleFactorial : ℝ)) =
        3692 * (((2 * (7 + i)).doubleFactorial : ℝ) / ((2 * (7 + i)).doubleFactorial : ℝ)) := by
        ring
      rw [hrew, div_self hne, mul_one]
    have hhead :
        ∑ j ∈ Finset.range 7,
          Polynomial.C (((e1SupCoeffAt (2 * j)).1 : ℝ) / ((e1SupCoeffAt (2 * j)).2 : ℝ)) *
            Polynomial.X ^ (2 * j) =
          Polynomial.C (3692 / 10000 : ℝ) *
            (∑ j ∈ Finset.range 7,
              Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) +
          Polynomial.C (25 / 10000 : ℝ) *
            (∑ j ∈ Finset.range 7,
              Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) +
          Polynomial.C (8 / 10000 : ℝ) := by
      rw [show Finset.range 7 = Finset.range (6 + 1) from rfl, poly_sum_range_succ_front,
          poly_sum_range_succ_front (fun j =>
            Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) 6]
      have h0 : Polynomial.C (((e1SupCoeffAt 0).1 : ℝ) / ((e1SupCoeffAt 0).2 : ℝ)) *
            Polynomial.X ^ 0 =
          Polynomial.C (3692 / 10000 : ℝ) *
            (Polynomial.C (1 / ((0 : ℕ).doubleFactorial : ℝ)) * Polynomial.X ^ 0) +
          Polynomial.C (25 / 10000 : ℝ) *
            (Polynomial.C (1 / ((0 : ℕ).doubleFactorial : ℝ)) * Polynomial.X ^ 0) +
          Polynomial.C (8 / 10000 : ℝ) := by
        have hdf0 : (0 : ℕ).doubleFactorial = 1 := rfl
        have hc0 : e1SupCoeffAt 0 = (3725, 10000) := rfl
        rw [hc0, hdf0]
        dsimp only
        simp only [pow_zero, mul_one, Nat.cast_one, div_one, map_one, ← Polynomial.C_add]
        congr 1
        norm_num
      have h16 :
          ∑ i ∈ Finset.range 6,
            Polynomial.C (((e1SupCoeffAt (2 * (i + 1))).1 : ℝ) /
              ((e1SupCoeffAt (2 * (i + 1))).2 : ℝ)) * Polynomial.X ^ (2 * (i + 1)) =
          Polynomial.C (3692 / 10000 : ℝ) *
            (∑ i ∈ Finset.range 6,
              Polynomial.C (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (i + 1))) +
          Polynomial.C (25 / 10000 : ℝ) *
            (∑ i ∈ Finset.range 6,
              Polynomial.C (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (i + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < 6 := Finset.mem_range.mp hi
        have hcoeff : e1SupCoeffAt (2 * (i + 1)) = (3717, 10000 * dfactNat (2 * (i + 1))) := by
          have h1 : ¬ (2 * (i + 1) = 0) := by omega
          have h2 : 2 * (i + 1) % 2 = 0 := by omega
          have h3 : 2 * (i + 1) ≤ 12 := by omega
          unfold e1SupCoeffAt
          simp only [h1, h2, h3, ↓reduceIte]
        rw [hcoeff, dfactNat_eq_doubleFactorial]
        dsimp only
        rw [← mul_assoc, ← mul_assoc,
            ← Polynomial.C_mul, ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add]
        congr 2
        have hne : ((2 * (i + 1)).doubleFactorial : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * (i + 1)))
        push_cast
        rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
        have hrew : ((3692 / 10000 : ℝ) * (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) +
            (25 / 10000 : ℝ) * (1 / ((2 * (i + 1)).doubleFactorial : ℝ))) *
            (10000 * ((2 * (i + 1)).doubleFactorial : ℝ)) =
          3717 * (((2 * (i + 1)).doubleFactorial : ℝ) / ((2 * (i + 1)).doubleFactorial : ℝ)) := by
          ring
        rw [hrew, div_self hne, mul_one]
      simp only [Nat.mul_zero]
      rw [h0, h16]
      ring
    rw [htail, hhead]
    ring
  rw [heven, hodd]
  unfold e1PolySup
  ring

lemma e1PolySub_eq_rpolyToPoly :
    e1PolySub = rpolyToPoly (qpolyToReals e1SubCoeffs) := by
  unfold e1SubCoeffs
  rw [rpolyToPoly_qpolyFromFnAux]
  simp only [Nat.zero_add]
  rw [show (56 : ℕ) = 2 * 28 by rfl, poly_sum_range_two_mul]
  have hodd :
      ∑ j ∈ Finset.range 28,
        Polynomial.C (((e1SubCoeffAt (2 * j + 1)).1 : ℝ) / ((e1SubCoeffAt (2 * j + 1)).2 : ℝ)) *
          Polynomial.X ^ (2 * j + 1) =
        Polynomial.C (2945 / 10000 : ℝ) * sheppOddPoly 27 := by
    unfold sheppOddPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 28 := Finset.mem_range.mp hj
    have hcoeff : e1SubCoeffAt (2 * j + 1) = (2945, 10000 * dfactNat (2 * j + 1)) := by
      have h1 : ¬ (2 * j + 1 = 0) := by omega
      have h2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
      have h3 : 2 * j + 1 ≤ 55 := by omega
      unfold e1SubCoeffAt
      simp only [h1, h2, h3, ↓reduceIte]
    rw [hcoeff, dfactNat_eq_doubleFactorial]
    dsimp only
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hne : ((2 * j + 1).doubleFactorial : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * j + 1))
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
    have hrew : (2945 / 10000 : ℝ) * (1 / ((2 * j + 1).doubleFactorial : ℝ)) *
        (10000 * ((2 * j + 1).doubleFactorial : ℝ)) =
      2945 * (((2 * j + 1).doubleFactorial : ℝ) / ((2 * j + 1).doubleFactorial : ℝ)) := by
      ring
    rw [hrew, div_self hne, mul_one]
  have heven :
      ∑ j ∈ Finset.range 28,
        Polynomial.C (((e1SubCoeffAt (2 * j)).1 : ℝ) / ((e1SubCoeffAt (2 * j)).2 : ℝ)) *
          Polynomial.X ^ (2 * j) =
        Polynomial.C (3691 / 10000 : ℝ) * sheppEvenPoly 27 -
        Polynomial.C (15 / 10000 : ℝ) * sheppEvenPoly 6 -
        Polynomial.C (6 / 10000 : ℝ) := by
    rw [show (28 : ℕ) = 7 + 21 by rfl, Finset.sum_range_add]
    unfold sheppEvenPoly
    rw [show (27 + 1 : ℕ) = 7 + 21 by rfl, show (6 + 1 : ℕ) = 7 by rfl,
        Finset.sum_range_add, mul_add]
    have htail :
        ∑ i ∈ Finset.range 21,
          Polynomial.C (((e1SubCoeffAt (2 * (7 + i))).1 : ℝ) /
            ((e1SubCoeffAt (2 * (7 + i))).2 : ℝ)) * Polynomial.X ^ (2 * (7 + i)) =
          Polynomial.C (3691 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 21,
              Polynomial.C (1 / ((2 * (7 + i)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (7 + i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < 21 := Finset.mem_range.mp hi
      have hcoeff : e1SubCoeffAt (2 * (7 + i)) = (3691, 10000 * dfactNat (2 * (7 + i))) := by
        unfold e1SubCoeffAt
        split_ifs <;> first | rfl | omega
      rw [hcoeff, dfactNat_eq_doubleFactorial]
      dsimp only
      rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2
      have hne : ((2 * (7 + i)).doubleFactorial : ℝ) ≠ 0 :=
        ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * (7 + i)))
      push_cast
      rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
      have hrew : (3691 / 10000 : ℝ) * (1 / ((2 * (7 + i)).doubleFactorial : ℝ)) *
          (10000 * ((2 * (7 + i)).doubleFactorial : ℝ)) =
        3691 * (((2 * (7 + i)).doubleFactorial : ℝ) / ((2 * (7 + i)).doubleFactorial : ℝ)) := by
        ring
      rw [hrew, div_self hne, mul_one]
    have hhead :
        ∑ j ∈ Finset.range 7,
          Polynomial.C (((e1SubCoeffAt (2 * j)).1 : ℝ) / ((e1SubCoeffAt (2 * j)).2 : ℝ)) *
            Polynomial.X ^ (2 * j) =
          Polynomial.C (3691 / 10000 : ℝ) *
            (∑ j ∈ Finset.range 7,
              Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) -
          Polynomial.C (15 / 10000 : ℝ) *
            (∑ j ∈ Finset.range 7,
              Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) -
          Polynomial.C (6 / 10000 : ℝ) := by
      rw [show Finset.range 7 = Finset.range (6 + 1) from rfl, poly_sum_range_succ_front,
          poly_sum_range_succ_front (fun j =>
            Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)) 6]
      have h0 : Polynomial.C (((e1SubCoeffAt 0).1 : ℝ) / ((e1SubCoeffAt 0).2 : ℝ)) *
            Polynomial.X ^ 0 =
          Polynomial.C (3691 / 10000 : ℝ) *
            (Polynomial.C (1 / ((0 : ℕ).doubleFactorial : ℝ)) * Polynomial.X ^ 0) -
          Polynomial.C (15 / 10000 : ℝ) *
            (Polynomial.C (1 / ((0 : ℕ).doubleFactorial : ℝ)) * Polynomial.X ^ 0) -
          Polynomial.C (6 / 10000 : ℝ) := by
        have hdf0 : (0 : ℕ).doubleFactorial = 1 := rfl
        have hc0 : e1SubCoeffAt 0 = (3670, 10000) := rfl
        rw [hc0, hdf0]
        dsimp only
        simp only [pow_zero, mul_one, Nat.cast_one, div_one, map_one, ← Polynomial.C_sub]
        congr 1
        norm_num
      have h16 :
          ∑ i ∈ Finset.range 6,
            Polynomial.C (((e1SubCoeffAt (2 * (i + 1))).1 : ℝ) /
              ((e1SubCoeffAt (2 * (i + 1))).2 : ℝ)) * Polynomial.X ^ (2 * (i + 1)) =
          Polynomial.C (3691 / 10000 : ℝ) *
            (∑ i ∈ Finset.range 6,
              Polynomial.C (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (i + 1))) -
          Polynomial.C (15 / 10000 : ℝ) *
            (∑ i ∈ Finset.range 6,
              Polynomial.C (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) *
                Polynomial.X ^ (2 * (i + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < 6 := Finset.mem_range.mp hi
        have hcoeff : e1SubCoeffAt (2 * (i + 1)) = (3676, 10000 * dfactNat (2 * (i + 1))) := by
          have h1 : ¬ (2 * (i + 1) = 0) := by omega
          have h2 : 2 * (i + 1) % 2 = 0 := by omega
          have h3 : 2 * (i + 1) ≤ 12 := by omega
          unfold e1SubCoeffAt
          simp only [h1, h2, h3, ↓reduceIte]
        rw [hcoeff, dfactNat_eq_doubleFactorial]
        dsimp only
        rw [← mul_assoc, ← mul_assoc,
            ← Polynomial.C_mul, ← Polynomial.C_mul, ← sub_mul, ← Polynomial.C_sub]
        congr 2
        have hne : ((2 * (i + 1)).doubleFactorial : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast doubleFactorial_pos_nat (2 * (i + 1)))
        push_cast
        rw [div_eq_iff (mul_ne_zero (by norm_num : (10000 : ℝ) ≠ 0) hne)]
        have hrew : ((3691 / 10000 : ℝ) * (1 / ((2 * (i + 1)).doubleFactorial : ℝ)) -
            (15 / 10000 : ℝ) * (1 / ((2 * (i + 1)).doubleFactorial : ℝ))) *
            (10000 * ((2 * (i + 1)).doubleFactorial : ℝ)) =
          3676 * (((2 * (i + 1)).doubleFactorial : ℝ) / ((2 * (i + 1)).doubleFactorial : ℝ)) := by
          ring
        rw [hrew, div_self hne, mul_one]
      simp only [Nat.mul_zero]
      rw [h0, h16]
      ring
    rw [htail, hhead]
    ring
  rw [heven, hodd]
  unfold e1PolySub
  ring

/-! ## 4. Exact 4-Term Shepp Operator Bounds on `e1PolySub` and `e1PolySup` -/

lemma sheppPolyOp_sub (p q : Polynomial ℝ) :
    sheppPolyOp (p - q) = sheppPolyOp p - sheppPolyOp q := by
  unfold sheppPolyOp
  simp only [map_sub, mul_sub]
  ring

lemma sheppPolyOp_C (a : ℝ) : sheppPolyOp (Polynomial.C a) = -Polynomial.C a := by
  unfold sheppPolyOp
  simp

lemma e1PolySub_sheppOp_ge {z : ℝ} (hz : z ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ)) :
    (6 / 10000 : ℝ) ≤ (sheppPolyOp e1PolySub).eval z := by
  have heval : (sheppPolyOp e1PolySub).eval z =
      (6 / 10000 : ℝ) +
      z ^ 12 * ((15 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) -
        (3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * z ^ 42 -
        (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * z ^ 43) := by
    unfold e1PolySub
    rw [sheppPolyOp_add, sheppPolyOp_sub, sheppPolyOp_sub,
        sheppPolyOp_C_mul, sheppPolyOp_C_mul, sheppPolyOp_C_mul, sheppPolyOp_C,
        sheppPolyOp_even 27, sheppPolyOp_even 6, sheppPolyOp_odd 27]
    rw [show (2 * 27 + 2 : ℕ) = 56 by rfl, show (2 * 27 + 1 : ℕ) = 55 by rfl,
        show (2 * 27 : ℕ) = 54 by rfl, show (2 * 6 + 1 : ℕ) = 13 by rfl,
        show (2 * 6 : ℕ) = 12 by rfl]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.cast_ofNat]
    ring
  rw [heval]
  have hz12 : 0 ≤ z ^ 12 := by
    rw [show z ^ 12 = (z ^ 6) ^ 2 by ring]
    exact sq_nonneg _
  have habs : |z| ≤ 31 / 10 := abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩
  have hz42 : z ^ 42 ≤ (31 / 10 : ℝ) ^ 42 := by
    have h1 : |z ^ 42| ≤ (31 / 10 : ℝ) ^ 42 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg z) habs 42
    exact (abs_le.mp h1).2
  have hz43 : z ^ 43 ≤ (31 / 10 : ℝ) ^ 43 := by
    have h1 : |z ^ 43| ≤ (31 / 10 : ℝ) ^ 43 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg z) habs 43
    exact (abs_le.mp h1).2
  have hdom_nat := e1_L_dom_bounds.1
  rw [dfactNat_eq_doubleFactorial 55, dfactNat_eq_doubleFactorial 54,
      dfactNat_eq_doubleFactorial 12] at hdom_nat
  have hdom_r :
      (((3691 : ℝ) * 55 * ((55 : ℕ).doubleFactorial : ℝ) * 10 +
          2945 * 56 * ((54 : ℕ).doubleFactorial : ℝ) * 31) *
        (31 : ℝ) ^ 42 * ((12 : ℕ).doubleFactorial : ℝ)) ≤
      ((15 : ℝ) * 13 * ((54 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) *
        (10 : ℝ) ^ 43) := by
    have h0 :
        (((3691 * 55 * (55 : ℕ).doubleFactorial * 10 +
            2945 * 56 * (54 : ℕ).doubleFactorial * 31) * 31 ^ 42 * (12 : ℕ).doubleFactorial : ℕ) : ℝ) ≤
          ((15 * 13 * (54 : ℕ).doubleFactorial * (55 : ℕ).doubleFactorial * 10 ^ 43 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdom_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h0
  have hd12 : (0 : ℝ) < ((12 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 12
  have hd54 : (0 : ℝ) < ((54 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 54
  have hd55 : (0 : ℝ) < ((55 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 55
  have hden_pos :
      (0 : ℝ) < 10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((54 : ℕ).doubleFactorial : ℝ) *
        ((55 : ℕ).doubleFactorial : ℝ) * (10 : ℝ) ^ 43 := by positivity
  have hdom :
      (3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * (31 / 10 : ℝ) ^ 42 +
        (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (31 / 10 : ℝ) ^ 43 ≤
      (15 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
    have hmul := div_le_div_of_nonneg_right hdom_r (le_of_lt hden_pos)
    have hlhs :
        (((3691 : ℝ) * 55 * ((55 : ℕ).doubleFactorial : ℝ) * 10 +
            2945 * 56 * ((54 : ℕ).doubleFactorial : ℝ) * 31) *
          (31 : ℝ) ^ 42 * ((12 : ℕ).doubleFactorial : ℝ)) /
          (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((54 : ℕ).doubleFactorial : ℝ) *
            ((55 : ℕ).doubleFactorial : ℝ) * (10 : ℝ) ^ 43) =
        (3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * (31 / 10 : ℝ) ^ 42 +
          (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (31 / 10 : ℝ) ^ 43 := by
      rw [div_eq_iff (ne_of_gt hden_pos), div_pow, div_pow,
          pow_succ (31 : ℝ) 42, pow_succ (10 : ℝ) 42]
      set p31 : ℝ := (31 : ℝ) ^ 42
      set p10 : ℝ := (10 : ℝ) ^ 42
      have hp10 : p10 ≠ 0 := by dsimp only [p10]; positivity
      have hrew :
          ((3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * (p31 / p10) +
            (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) *
              (p31 * 31 / (p10 * 10))) *
            (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((54 : ℕ).doubleFactorial : ℝ) *
              ((55 : ℕ).doubleFactorial : ℝ) * (p10 * 10)) =
          (3691 : ℝ) * 55 * ((55 : ℕ).doubleFactorial : ℝ) * 10 * p31 *
            ((12 : ℕ).doubleFactorial : ℝ) *
            (((54 : ℕ).doubleFactorial : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * (p10 / p10) +
          (2945 : ℝ) * 56 * ((54 : ℕ).doubleFactorial : ℝ) * 31 * p31 *
            ((12 : ℕ).doubleFactorial : ℝ) *
            (((55 : ℕ).doubleFactorial : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) *
            ((p10 * 10) / (p10 * 10)) := by
        ring
      rw [hrew, div_self (ne_of_gt hd54), div_self (ne_of_gt hd55),
          div_self hp10, div_self (mul_ne_zero hp10 (by norm_num : (10 : ℝ) ≠ 0))]
      ring
    have hrhs :
        ((15 : ℝ) * 13 * ((54 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) *
          (10 : ℝ) ^ 43) /
          (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((54 : ℕ).doubleFactorial : ℝ) *
            ((55 : ℕ).doubleFactorial : ℝ) * (10 : ℝ) ^ 43) =
        (15 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
      rw [div_eq_iff (ne_of_gt hden_pos)]
      set p10 : ℝ := (10 : ℝ) ^ 43
      have hrew :
          (15 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) *
            (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((54 : ℕ).doubleFactorial : ℝ) *
              ((55 : ℕ).doubleFactorial : ℝ) * p10) =
          (15 : ℝ) * 13 * ((54 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) * p10 *
            (((12 : ℕ).doubleFactorial : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
        ring
      rw [hrew, div_self (ne_of_gt hd12), mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hc54_nn : (0 : ℝ) ≤ (3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) := by
    positivity
  have hc55_nn : (0 : ℝ) ≤ (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) := by
    positivity
  have hbr :
      0 ≤ (15 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) -
        (3691 / 10000 : ℝ) * ((55 : ℝ) / ((54 : ℕ).doubleFactorial : ℝ)) * z ^ 42 -
        (2945 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * z ^ 43 := by
    have h1 := mul_le_mul_of_nonneg_left hz42 hc54_nn
    have h2 := mul_le_mul_of_nonneg_left hz43 hc55_nn
    linarith
  linarith [mul_nonneg hz12 hbr]

lemma e1PolySup_neg_sheppOp_ge {z : ℝ} (hz : z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ)) :
    (8 / 10000 : ℝ) ≤ -((sheppPolyOp e1PolySup).eval z) := by
  have heval : -((sheppPolyOp e1PolySup).eval z) =
      (8 / 10000 : ℝ) +
      (3692 / 10000 : ℝ) * ((57 : ℝ) / ((56 : ℕ).doubleFactorial : ℝ)) * z ^ 56 +
      z ^ 12 * ((25 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) +
        (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * z ^ 43) := by
    unfold e1PolySup
    rw [sheppPolyOp_add, sheppPolyOp_add, sheppPolyOp_add,
        sheppPolyOp_C_mul, sheppPolyOp_C_mul, sheppPolyOp_C_mul, sheppPolyOp_C,
        sheppPolyOp_even 28, sheppPolyOp_even 6, sheppPolyOp_odd 27]
    rw [show (2 * 28 + 1 : ℕ) = 57 by rfl, show (2 * 28 : ℕ) = 56 by rfl,
        show (2 * 6 + 1 : ℕ) = 13 by rfl, show (2 * 6 : ℕ) = 12 by rfl,
        show (2 * 27 + 2 : ℕ) = 56 by rfl, show (2 * 27 + 1 : ℕ) = 55 by rfl]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]
    ring
  rw [heval]
  have hz56 : 0 ≤ z ^ 56 := by
    rw [show z ^ 56 = (z ^ 28) ^ 2 by ring]
    exact sq_nonneg _
  have hz12 : 0 ≤ z ^ 12 := by
    rw [show z ^ 12 = (z ^ 6) ^ 2 by ring]
    exact sq_nonneg _
  have habs : |z| ≤ 33 / 10 := abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩
  have hz43_lo : -(33 / 10 : ℝ) ^ 43 ≤ z ^ 43 := by
    have h1 : |z ^ 43| ≤ (33 / 10 : ℝ) ^ 43 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg z) habs 43
    exact (abs_le.mp h1).1
  have hdom_nat := e1_L_dom_bounds.2
  rw [dfactNat_eq_doubleFactorial 55, dfactNat_eq_doubleFactorial 12] at hdom_nat
  have hdom_r :
      ((2946 : ℝ) * 56 * (33 : ℝ) ^ 43 * ((12 : ℕ).doubleFactorial : ℝ)) ≤
      ((25 : ℝ) * 13 * ((55 : ℕ).doubleFactorial : ℝ) * (10 : ℝ) ^ 43) := by
    have h0 :
        ((2946 * 56 * 33 ^ 43 * (12 : ℕ).doubleFactorial : ℕ) : ℝ) ≤
          ((25 * 13 * (55 : ℕ).doubleFactorial * 10 ^ 43 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdom_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h0
  have hd12 : (0 : ℝ) < ((12 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 12
  have hd55 : (0 : ℝ) < ((55 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 55
  have hd56 : (0 : ℝ) < ((56 : ℕ).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat 56
  have hden_pos :
      (0 : ℝ) < 10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) *
        (10 : ℝ) ^ 43 := by positivity
  have hdom :
      (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (33 / 10 : ℝ) ^ 43 ≤
        (25 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
    have hmul := div_le_div_of_nonneg_right hdom_r (le_of_lt hden_pos)
    have hlhs :
        ((2946 : ℝ) * 56 * (33 : ℝ) ^ 43 * ((12 : ℕ).doubleFactorial : ℝ)) /
          (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) *
            (10 : ℝ) ^ 43) =
        (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (33 / 10 : ℝ) ^ 43 := by
      rw [div_eq_iff (ne_of_gt hden_pos), div_pow]
      set p33 : ℝ := (33 : ℝ) ^ 43
      set p10 : ℝ := (10 : ℝ) ^ 43
      have hp10 : p10 ≠ 0 := by dsimp only [p10]; positivity
      have hrew :
          (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (p33 / p10) *
            (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) * p10) =
          (2946 : ℝ) * 56 * p33 * ((12 : ℕ).doubleFactorial : ℝ) *
            (((55 : ℕ).doubleFactorial : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * (p10 / p10) := by
        ring
      rw [hrew, div_self (ne_of_gt hd55), div_self hp10, mul_one, mul_one]
    have hrhs :
        ((25 : ℝ) * 13 * ((55 : ℕ).doubleFactorial : ℝ) * (10 : ℝ) ^ 43) /
          (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) *
            (10 : ℝ) ^ 43) =
        (25 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
      rw [div_eq_iff (ne_of_gt hden_pos)]
      set p10 : ℝ := (10 : ℝ) ^ 43
      have hrew :
          (25 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) *
            (10000 * ((12 : ℕ).doubleFactorial : ℝ) * ((55 : ℕ).doubleFactorial : ℝ) * p10) =
          (25 : ℝ) * 13 * ((55 : ℕ).doubleFactorial : ℝ) * p10 *
            (((12 : ℕ).doubleFactorial : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) := by
        ring
      rw [hrew, div_self (ne_of_gt hd12), mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hc55_nn : (0 : ℝ) ≤ (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) := by
    positivity
  have hbr :
      0 ≤ (25 / 10000 : ℝ) * ((13 : ℝ) / ((12 : ℕ).doubleFactorial : ℝ)) +
        (2946 / 10000 : ℝ) * ((56 : ℝ) / ((55 : ℕ).doubleFactorial : ℝ)) * z ^ 43 := by
    have h1 := mul_le_mul_of_nonneg_left hz43_lo hc55_nn
    linarith
  have ht56_nn :
      0 ≤ (3692 / 10000 : ℝ) * ((57 : ℝ) / ((56 : ℕ).doubleFactorial : ℝ)) * z ^ 56 := by
    positivity
  linarith [mul_nonneg hz12 hbr]

/-! ## 5. Certificate Dispatch Wrappers & Complete E1 Envelope Closure (`C96`) -/

lemma e1Scale_pos : (0 : ℝ) < (e1Scale : ℝ) := by
  unfold e1Scale
  norm_num

lemma cell_abs_le_of_cert
    {qs : List (ℤ × ℕ)} (hpos : qpolyAllPosDen qs = true)
    {m : ℤ} {d rNum rDen : ℕ} {cap : ℤ}
    (hcert : cellAbsLe m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs) cap = true)
    (hd : 0 < d) (hrDen : 0 < rDen)
    {z : ℝ} (hz : |z - (m : ℝ) / (d : ℝ)| ≤ (rNum : ℝ) / (rDen : ℝ)) :
    |rpolyEval (qpolyToReals qs) z| ≤ (cap : ℝ) / (e1Scale : ℝ) := by
  simp only [cellAbsLe, decide_eq_true_eq] at hcert
  have hbox := qpolyAllPosDen_polyInBox e1Scale qs hpos
  have hb := cellBounds_sound (e1Scale : ℝ) e1Scale_pos m hd hrDen _ _ _ hbox z hz
  have hlo : -(cap : ℝ) ≤ (e1Scale : ℝ) * rpolyEval (qpolyToReals qs) z := by
    have h1 : ((-cap : ℤ) : ℝ) ≤
        ((cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).1 : ℝ) := by
      exact_mod_cast hcert.1
    rw [Int.cast_neg] at h1
    linarith [hb.1]
  have hhi : (e1Scale : ℝ) * rpolyEval (qpolyToReals qs) z ≤ (cap : ℝ) := by
    have h2 : ((cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).2 : ℝ) ≤
        (cap : ℝ) := by
      exact_mod_cast hcert.2
    linarith [hb.2]
  have habs : |(e1Scale : ℝ) * rpolyEval (qpolyToReals qs) z| ≤ (cap : ℝ) :=
    abs_le.mpr ⟨hlo, hhi⟩
  rw [abs_mul, abs_of_pos e1Scale_pos] at habs
  rw [le_div_iff₀ e1Scale_pos, mul_comm]
  exact habs

lemma cell_lt_of_cert
    {qs : List (ℤ × ℕ)} (hpos : qpolyAllPosDen qs = true)
    {m : ℤ} {d rNum rDen : ℕ} {thr : ℤ}
    (hcert : (cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).2 < thr)
    (hd : 0 < d) (hrDen : 0 < rDen)
    {z : ℝ} (hz : |z - (m : ℝ) / (d : ℝ)| ≤ (rNum : ℝ) / (rDen : ℝ)) :
    rpolyEval (qpolyToReals qs) z < (thr : ℝ) / (e1Scale : ℝ) := by
  have hbox := qpolyAllPosDen_polyInBox e1Scale qs hpos
  have hb := cellBounds_sound (e1Scale : ℝ) e1Scale_pos m hd hrDen _ _ _ hbox z hz
  have hthr : ((cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).2 : ℝ) <
      (thr : ℝ) := by
    exact_mod_cast hcert
  rw [lt_div_iff₀ e1Scale_pos, mul_comm]
  linarith [hb.2]

lemma cell_gt_of_cert
    {qs : List (ℤ × ℕ)} (hpos : qpolyAllPosDen qs = true)
    {m : ℤ} {d rNum rDen : ℕ} {thr : ℤ}
    (hcert : thr < (cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).1)
    (hd : 0 < d) (hrDen : 0 < rDen)
    {z : ℝ} (hz : |z - (m : ℝ) / (d : ℝ)| ≤ (rNum : ℝ) / (rDen : ℝ)) :
    (thr : ℝ) / (e1Scale : ℝ) < rpolyEval (qpolyToReals qs) z := by
  have hbox := qpolyAllPosDen_polyInBox e1Scale qs hpos
  have hb := cellBounds_sound (e1Scale : ℝ) e1Scale_pos m hd hrDen _ _ _ hbox z hz
  have hthr : (thr : ℝ) <
      ((cellBounds m d rNum rDen (qpolyBoxLo e1Scale qs) (qpolyBoxHi e1Scale qs)).1 : ℝ) := by
    exact_mod_cast hcert
  rw [div_lt_iff₀ e1Scale_pos, mul_comm]
  linarith [hb.1]

lemma pos_point_abs_le_of_cert
    {qs : List (ℤ × ℕ)} (hnn : qpolyAllNonneg qs = true)
    {yNum yDen : ℕ} {cap : ℤ}
    (hcert : pointUpperHorner yNum yDen (qpolyBoxHi e1Scale qs) ≤ cap)
    (hyDen : 0 < yDen)
    {z : ℝ} (hz0 : 0 ≤ z) (hzy : z ≤ (yNum : ℝ) / (yDen : ℝ)) :
    |rpolyEval (qpolyToReals qs) z| ≤ (cap : ℝ) / (e1Scale : ℝ) := by
  rcases qpolyAllNonneg_props qs hnn with ⟨hpos, hrnn⟩
  have hbox := qpolyAllPosDen_polyInBox e1Scale qs hpos
  have hmono := rpolyEval_mono_nonneg (qpolyToReals qs) hrnn hz0 hzy
  have hpt := pointUpperHorner_sound (e1Scale : ℝ) e1Scale_pos yNum hyDen _ _ _ hbox hrnn
  have hcap : (pointUpperHorner yNum yDen (qpolyBoxHi e1Scale qs) : ℝ) ≤ (cap : ℝ) := by
    exact_mod_cast hcert
  rw [abs_of_nonneg hmono.1, le_div_iff₀ e1Scale_pos, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hmono.2 (le_of_lt e1Scale_pos)
  linarith [hpt.2]

lemma e1_sup_eval_eq (z : ℝ) :
    e1PolySup.eval z = rpolyEval (qpolyToReals e1SupCoeffs) z := by
  rw [e1PolySup_eq_rpolyToPoly, rpolyToPoly_eval]

lemma e1_sub_eval_eq (z : ℝ) :
    e1PolySub.eval z = rpolyEval (qpolyToReals e1SubCoeffs) z := by
  rw [e1PolySub_eq_rpolyToPoly, rpolyToPoly_eval]

lemma e1_sup_d4_eval_eq (z : ℝ) :
    (Polynomial.derivative^[4] e1PolySup).eval z = rpolyEval (qpolyToReals e1SupD4Coeffs) z := by
  change (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
    (Polynomial.derivative e1PolySup)))).eval z = _
  rw [e1PolySup_eq_rpolyToPoly, rpolyToPoly_qpolyDeriv, rpolyToPoly_qpolyDeriv,
      rpolyToPoly_qpolyDeriv, rpolyToPoly_qpolyDeriv, rpolyToPoly_eval]
  rfl

lemma e1_sub_d4_eval_eq (z : ℝ) :
    (Polynomial.derivative^[4] e1PolySub).eval z = rpolyEval (qpolyToReals e1SubD4Coeffs) z := by
  change (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
    (Polynomial.derivative e1PolySub)))).eval z = _
  rw [e1PolySub_eq_rpolyToPoly, rpolyToPoly_qpolyDeriv, rpolyToPoly_qpolyDeriv,
      rpolyToPoly_qpolyDeriv, rpolyToPoly_qpolyDeriv, rpolyToPoly_eval]
  rfl

lemma e1_sup_time_eval_eq (z : ℝ) :
    3 * e1PolySup.eval z + 5 * z * (Polynomial.derivative e1PolySup).eval z +
      z ^ 2 * (Polynomial.derivative^[2] e1PolySup).eval z =
        rpolyEval (qpolyToReals e1SupTimeCoeffs) z := by
  rw [e1PolySup_eq_rpolyToPoly]
  exact (rpolyEval_qpolyTime e1SupCoeffs z).symm

lemma e1_sub_time_eval_eq (z : ℝ) :
    3 * e1PolySub.eval z + 5 * z * (Polynomial.derivative e1PolySub).eval z +
      z ^ 2 * (Polynomial.derivative^[2] e1PolySub).eval z =
        rpolyEval (qpolyToReals e1SubTimeCoeffs) z := by
  rw [e1PolySub_eq_rpolyToPoly]
  exact (rpolyEval_qpolyTime e1SubCoeffs z).symm

lemma e1_sup_shift_eval_eq (z : ℝ) :
    3 * (Polynomial.derivative^[2] e1PolySup).eval z +
      z * (Polynomial.derivative^[3] e1PolySup).eval z =
        rpolyEval (qpolyToReals e1SupShiftCoeffs) z := by
  rw [e1PolySup_eq_rpolyToPoly]
  exact (rpolyEval_qpolyShift e1SupCoeffs z).symm

lemma e1_sub_shift_eval_eq (z : ℝ) :
    3 * (Polynomial.derivative^[2] e1PolySub).eval z +
      z * (Polynomial.derivative^[3] e1PolySub).eval z =
        rpolyEval (qpolyToReals e1SubShiftCoeffs) z := by
  rw [e1PolySub_eq_rpolyToPoly]
  exact (rpolyEval_qpolyShift e1SubCoeffs z).symm

lemma e1_sup_subX_eval_eq (z : ℝ) :
    e1PolySup.eval z - z = rpolyEval (qpolyToReals e1SupSubXCoeffs) z := by
  rw [e1_sup_eval_eq]
  have hcons : e1SupCoeffs =
      (3725, 10000) :: (2946, 10000) :: qpolyFromFnAux e1SupCoeffAt 2 55 := rfl
  unfold e1SupSubXCoeffs
  rw [hcons]
  symm
  apply rpolyEval_qpolySubX
  decide

lemma e1_sub_subX_eval_eq (z : ℝ) :
    e1PolySub.eval z - z = rpolyEval (qpolyToReals e1SubSubXCoeffs) z := by
  rw [e1_sub_eval_eq]
  have hcons : e1SubCoeffs =
      (3670, 10000) :: (2945, 10000) :: qpolyFromFnAux e1SubCoeffAt 2 54 := rfl
  unfold e1SubSubXCoeffs
  rw [hcons]
  symm
  apply rpolyEval_qpolySubX
  decide

/-- Complete pure-kernel Hermite–Shepp terminal envelope audit and global bracket for all
horizons `m ≥ 95,001`: certifies all seven interval inequalities on `e1PolySub` (degree 55) and
`e1PolySup` (degree 56) — including the exact derivative error bounds `err_sub ≤ 102974 / 10^9`
and `err_sup ≤ 437948 / 10^9` against `min L(g_sub) ≥ 6 / 10000` and
`min (-L(g_sup)) ≥ 8 / 10000`, dead-zone negativity on `[-3.2, -3.0]`, overshoot dominance
on `[0.84, 0.85]`, majorization on `[-3.3, 1.5]`, left-tail crossing on `[-3.3, -3.1]`, and
interior dominance `g_sup < uTailProfile` on `[-2.1, 0.1]` — and instantiates
`gluedLowerVal_le_valAt` and `gluedUpperVal_ge_valAt` via `e1_fixed_pad_33_div_10000_subset`
to prove `gluedLowerVal e1PolySub m h ≤ valAt h m ≤ gluedUpperVal e1PolySup m h` for ALL
`m ≥ 95,001` and `h ≤ m`. -/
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
      gluedLowerVal e1PolySub m h ≤ valAt h m ∧ valAt h m ≤ gluedUpperVal e1PolySup m h) := by
  have hwf := e1_qpoly_wellformed
  have hpos := e1_pos_point_bounds
  have hSup_nn : qpolyAllNonneg e1SupCoeffs = true := hwf.1
  have hSub_nn : qpolyAllNonneg e1SubCoeffs = true := hwf.2.1
  have hSupD4_nn : qpolyAllNonneg e1SupD4Coeffs = true := hwf.2.2.1
  have hSupTime_nn : qpolyAllNonneg e1SupTimeCoeffs = true := hwf.2.2.2.1
  have hSupShift_nn : qpolyAllNonneg e1SupShiftCoeffs = true := hwf.2.2.2.2.1
  have hSubD4_nn : qpolyAllNonneg e1SubD4Coeffs = true := hwf.2.2.2.2.2.1
  have hSubTime_nn : qpolyAllNonneg e1SubTimeCoeffs = true := hwf.2.2.2.2.2.2.1
  have hSubShift_nn : qpolyAllNonneg e1SubShiftCoeffs = true := hwf.2.2.2.2.2.2.2.1
  have hSupSubX_pos : qpolyAllPosDen e1SupSubXCoeffs = true := hwf.2.2.2.2.2.2.2.2.1
  have hSubSubX_pos : qpolyAllPosDen e1SubSubXCoeffs = true := hwf.2.2.2.2.2.2.2.2.2
  have hSup_pos : qpolyAllPosDen e1SupCoeffs = true := (qpolyAllNonneg_props _ hSup_nn).1
  have hSub_pos : qpolyAllPosDen e1SubCoeffs = true := (qpolyAllNonneg_props _ hSub_nn).1
  have hSupD4_pos : qpolyAllPosDen e1SupD4Coeffs = true := (qpolyAllNonneg_props _ hSupD4_nn).1
  have hSupTime_pos : qpolyAllPosDen e1SupTimeCoeffs = true := (qpolyAllNonneg_props _ hSupTime_nn).1
  have hSupShift_pos : qpolyAllPosDen e1SupShiftCoeffs = true := (qpolyAllNonneg_props _ hSupShift_nn).1
  have hSubD4_pos : qpolyAllPosDen e1SubD4Coeffs = true := (qpolyAllNonneg_props _ hSubD4_nn).1
  have hSubTime_pos : qpolyAllPosDen e1SubTimeCoeffs = true := (qpolyAllNonneg_props _ hSubTime_nn).1
  have hSubShift_pos : qpolyAllPosDen e1SubShiftCoeffs = true := (qpolyAllNonneg_props _ hSubShift_nn).1
  -- Cap ratio identities
  have hM4Sup_eq : (e1M4SupCap : ℝ) / (e1Scale : ℝ) = (57032980 : ℝ) / 10 ^ 6 := by
    unfold e1M4SupCap e1CapUnit e1Scale; push_cast; norm_num
  have hMtSup_eq : (e1MtSupCap : ℝ) / (e1Scale : ℝ) = (49139440 : ℝ) / 10 ^ 6 := by
    unfold e1MtSupCap e1CapUnit e1Scale; push_cast; norm_num
  have hMsSup_eq : (e1MsSupCap : ℝ) / (e1Scale : ℝ) = (49135667 : ℝ) / 10 ^ 6 := by
    unfold e1MsSupCap e1CapUnit e1Scale; push_cast; norm_num
  have hM4Sub_eq : (e1M4SubCap : ℝ) / (e1Scale : ℝ) = (9211454 : ℝ) / 10 ^ 6 := by
    unfold e1M4SubCap e1CapUnit e1Scale; push_cast; norm_num
  have hMtSub_eq : (e1MtSubCap : ℝ) / (e1Scale : ℝ) = (15354390 : ℝ) / 10 ^ 6 := by
    unfold e1MtSubCap e1CapUnit e1Scale; push_cast; norm_num
  have hMsSub_eq : (e1MsSubCap : ℝ) / (e1Scale : ℝ) = (10352780 : ℝ) / 10 ^ 6 := by
    unfold e1MsSubCap e1CapUnit e1Scale; push_cast; norm_num
  -- (i) Dead-zone negativity: e1PolySub.eval z < 0 on [-3.2, -3.0]
  have hsub_dead : ∀ z ∈ Set.Icc (-(16 / 5 : ℝ)) (-3 : ℝ), e1PolySub.eval z < 0 := by
    intro z hz
    rw [e1_sub_eval_eq]
    have hlt := cell_lt_of_cert hSub_pos e1_cell_subDead_0 (by decide) (by decide) (z := z)
      (by rw [abs_le]; constructor <;> (push_cast; linarith [hz.1, hz.2]))
    simpa only [Int.cast_zero, zero_div] using hlt
  -- (ii) Lower envelope derivative/operator bounds
  have hsub_M4 : ∀ ξ ∈ Set.Icc (-(31 / 10 : ℝ) - (33 : ℝ) / 10000) ((17 / 20 : ℝ) + (33 : ℝ) / 10000),
      |(Polynomial.derivative^[4] e1PolySub).eval ξ| ≤ (9211454 : ℝ) / 10 ^ 6 := by
    intro ξ hξ
    rw [e1_sub_d4_eval_eq, ← hM4Sub_eq]
    rcases le_or_gt 0 ξ with h0 | h0
    · exact pos_point_abs_le_of_cert hSubD4_nn hpos.2.2.2.1 (by decide) h0
        (by push_cast; linarith [hξ.2])
    · exact cell_abs_le_of_cert hSubD4_pos e1_cell_subD4_0 (by decide) (by decide)
        (by rw [abs_le]; constructor <;> (push_cast; linarith [hξ.1, h0]))
  have hsub_Mtime : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
      |3 * e1PolySub.eval ζ + 5 * ζ * (Polynomial.derivative e1PolySub).eval ζ +
        ζ ^ 2 * (Polynomial.derivative^[2] e1PolySub).eval ζ| ≤ (15354390 : ℝ) / 10 ^ 6 := by
    intro ζ hζ
    rw [e1_sub_time_eval_eq, ← hMtSub_eq]
    rcases le_or_gt 0 ζ with h0 | h0
    · exact pos_point_abs_le_of_cert hSubTime_nn hpos.2.2.2.2.1 (by decide) h0
        (by push_cast; linarith [hζ.2])
    · rcases le_or_gt (-(31 / 20 : ℝ)) ζ with hmid | hmid
      · exact cell_abs_le_of_cert hSubTime_pos e1_cell_subTime_1 (by decide) (by decide)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hmid, h0]))
      · exact cell_abs_le_of_cert hSubTime_pos e1_cell_subTime_0 (by decide) (by decide)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hζ.1, hmid]))
  have hsub_Mshift : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
      |3 * (Polynomial.derivative^[2] e1PolySub).eval ζ +
        ζ * (Polynomial.derivative^[3] e1PolySub).eval ζ| ≤ (10352780 : ℝ) / 10 ^ 6 := by
    intro ζ hζ
    rw [e1_sub_shift_eval_eq, ← hMsSub_eq]
    rcases le_or_gt 0 ζ with h0 | h0
    · exact pos_point_abs_le_of_cert hSubShift_nn hpos.2.2.2.2.2 (by decide) h0
        (by push_cast; linarith [hζ.2])
    · rcases le_or_gt (-(31 / 20 : ℝ)) ζ with hmid | hmid
      · exact cell_abs_le_of_cert hSubShift_pos e1_cell_subShift_1 (by decide) (by decide)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hmid, h0]))
      · exact cell_abs_le_of_cert hSubShift_pos e1_cell_subShift_0 (by decide) (by decide)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hζ.1, hmid]))
  have hsub_err :
      ((9211454 : ℝ) / 10 ^ 6 + 3 * ((15354390 : ℝ) / 10 ^ 6) +
        6 * ((10352780 : ℝ) / 10 ^ 6)) / (12 * (95001 : ℝ)) ≤ (102974 : ℝ) / 10 ^ 9 := by
    norm_num
  have hsub_L : ∀ z ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
      (6 / 10000 : ℝ) ≤ (sheppPolyOp e1PolySub).eval z := fun _ hz => e1PolySub_sheppOp_ge hz
  -- (iii) Upper envelope derivative/operator bounds
  have hsup_M4 : ∀ ξ ∈ Set.Icc (-(33 / 10 : ℝ) - (33 : ℝ) / 10000) ((3 / 2 : ℝ) + (33 : ℝ) / 10000),
      |(Polynomial.derivative^[4] e1PolySup).eval ξ| ≤ (57032980 : ℝ) / 10 ^ 6 := by
    intro ξ hξ
    rw [e1_sup_d4_eval_eq, ← hM4Sup_eq]
    rcases le_or_gt 0 ξ with h0 | h0
    · exact pos_point_abs_le_of_cert hSupD4_nn hpos.1 (by decide) h0
        (by push_cast; linarith [hξ.2])
    · exact cell_abs_le_of_cert hSupD4_pos e1_cell_supD4_0 (by decide) (by decide)
        (by rw [abs_le]; constructor <;> (push_cast; linarith [hξ.1, h0]))
  have hsup_Mtime : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      |3 * e1PolySup.eval ζ + 5 * ζ * (Polynomial.derivative e1PolySup).eval ζ +
        ζ ^ 2 * (Polynomial.derivative^[2] e1PolySup).eval ζ| ≤ (49139440 : ℝ) / 10 ^ 6 := by
    intro ζ hζ
    rw [e1_sup_time_eval_eq, ← hMtSup_eq]
    rcases le_or_gt 0 ζ with h0 | h0
    · exact pos_point_abs_le_of_cert hSupTime_nn hpos.2.1 (by decide) h0
        (by push_cast; linarith [hζ.2])
    · exact cell_abs_le_of_cert hSupTime_pos e1_cell_supTime_0 (by decide) (by decide)
        (by rw [abs_le]; constructor <;> (push_cast; linarith [hζ.1, h0]))
  have hsup_Mshift : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      |3 * (Polynomial.derivative^[2] e1PolySup).eval ζ +
        ζ * (Polynomial.derivative^[3] e1PolySup).eval ζ| ≤ (49135667 : ℝ) / 10 ^ 6 := by
    intro ζ hζ
    rw [e1_sup_shift_eval_eq, ← hMsSup_eq]
    rcases le_or_gt 0 ζ with h0 | h0
    · exact pos_point_abs_le_of_cert hSupShift_nn hpos.2.2.1 (by decide) h0
        (by push_cast; linarith [hζ.2])
    · exact cell_abs_le_of_cert hSupShift_pos e1_cell_supShift_0 (by decide) (by decide)
        (by rw [abs_le]; constructor <;> (push_cast; linarith [hζ.1, h0]))
  have hsup_err :
      ((57032980 : ℝ) / 10 ^ 6 + 3 * ((49139440 : ℝ) / 10 ^ 6) +
        6 * ((49135667 : ℝ) / 10 ^ 6)) / (12 * (95001 : ℝ)) ≤ (437948 : ℝ) / 10 ^ 9 := by
    norm_num
  have hsup_L : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      (8 / 10000 : ℝ) ≤ -((sheppPolyOp e1PolySup).eval z) := fun _ hz => e1PolySup_neg_sheppOp_ge hz
  -- (iv) Right overshoot dominance: e1PolySub.eval z < z on [0.84, 0.85]
  have hsub_ov : ∀ z ∈ Set.Icc (21 / 25 : ℝ) (17 / 20 : ℝ), e1PolySub.eval z < z := by
    intro z hz
    have hlt := cell_lt_of_cert hSubSubX_pos e1_cell_subOv_0 (by decide) (by decide) (z := z)
      (by rw [abs_le]; constructor <;> (push_cast; linarith [hz.1, hz.2]))
    rw [← e1_sub_subX_eval_eq z] at hlt
    simp only [Int.cast_zero, zero_div] at hlt
    linarith
  -- (v) Majorization: z < e1PolySup.eval z on [-3.3, 1.5]
  have hsup_maj : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ), z < e1PolySup.eval z := by
    intro z hz
    rcases le_or_gt z 0 with hz0 | hz0
    · -- On [-3.3, 0], e1PolySup.eval z > 0 ≥ z
      have hpos_val : 0 < e1PolySup.eval z := by
        rw [e1_sup_eval_eq]
        rcases le_or_gt z (-(231 / 80 : ℝ)) with h1 | h1
        · simpa only [Int.cast_zero, zero_div] using
            cell_gt_of_cert hSup_pos e1_cell_supPos_0 (by decide) (by decide) (z := z)
              (by rw [abs_le]; constructor <;> (push_cast; linarith [hz.1, h1]))
        · rcases le_or_gt z (-(99 / 40 : ℝ)) with h2 | h2
          · simpa only [Int.cast_zero, zero_div] using
              cell_gt_of_cert hSup_pos e1_cell_supPos_1 (by decide) (by decide) (z := z)
                (by rw [abs_le]; constructor <;> (push_cast; linarith [h1, h2]))
          · rcases le_or_gt z (-(33 / 20 : ℝ)) with h3 | h3
            · simpa only [Int.cast_zero, zero_div] using
                cell_gt_of_cert hSup_pos e1_cell_supPos_2 (by decide) (by decide) (z := z)
                  (by rw [abs_le]; constructor <;> (push_cast; linarith [h2, h3]))
            · simpa only [Int.cast_zero, zero_div] using
                cell_gt_of_cert hSup_pos e1_cell_supPos_3 (by decide) (by decide) (z := z)
                  (by rw [abs_le]; constructor <;> (push_cast; linarith [h3, hz0]))
      linarith
    · -- On (0, 1.5], 0 < e1PolySup.eval z - z across 10 cells
      have hdiff : 0 < e1PolySup.eval z - z := by
        rw [e1_sup_subX_eval_eq]
        rcases le_or_gt z (3 / 8 : ℝ) with h1 | h1
        · simpa only [Int.cast_zero, zero_div] using
            cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_0 (by decide) (by decide) (z := z)
              (by rw [abs_le]; constructor <;> (push_cast; linarith [hz0, h1]))
        · rcases le_or_gt z (9 / 16 : ℝ) with h2 | h2
          · simpa only [Int.cast_zero, zero_div] using
              cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_1 (by decide) (by decide) (z := z)
                (by rw [abs_le]; constructor <;> (push_cast; linarith [h1, h2]))
          · rcases le_or_gt z (21 / 32 : ℝ) with h3 | h3
            · simpa only [Int.cast_zero, zero_div] using
                cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_2 (by decide) (by decide) (z := z)
                  (by rw [abs_le]; constructor <;> (push_cast; linarith [h2, h3]))
            · rcases le_or_gt z (3 / 4 : ℝ) with h4 | h4
              · simpa only [Int.cast_zero, zero_div] using
                  cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_3 (by decide) (by decide) (z := z)
                    (by rw [abs_le]; constructor <;> (push_cast; linarith [h3, h4]))
              · rcases le_or_gt z (27 / 32 : ℝ) with h5 | h5
                · simpa only [Int.cast_zero, zero_div] using
                    cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_4 (by decide) (by decide) (z := z)
                      (by rw [abs_le]; constructor <;> (push_cast; linarith [h4, h5]))
                · rcases le_or_gt z (15 / 16 : ℝ) with h6 | h6
                  · simpa only [Int.cast_zero, zero_div] using
                      cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_5 (by decide) (by decide) (z := z)
                        (by rw [abs_le]; constructor <;> (push_cast; linarith [h5, h6]))
                  · rcases le_or_gt z (33 / 32 : ℝ) with h7 | h7
                    · simpa only [Int.cast_zero, zero_div] using
                        cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_6 (by decide) (by decide) (z := z)
                          (by rw [abs_le]; constructor <;> (push_cast; linarith [h6, h7]))
                    · rcases le_or_gt z (9 / 8 : ℝ) with h8 | h8
                      · simpa only [Int.cast_zero, zero_div] using
                          cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_7 (by decide) (by decide) (z := z)
                            (by rw [abs_le]; constructor <;> (push_cast; linarith [h7, h8]))
                      · rcases le_or_gt z (21 / 16 : ℝ) with h9 | h9
                        · simpa only [Int.cast_zero, zero_div] using
                            cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_8 (by decide) (by decide) (z := z)
                              (by rw [abs_le]; constructor <;> (push_cast; linarith [h8, h9]))
                        · simpa only [Int.cast_zero, zero_div] using
                            cell_gt_of_cert hSupSubX_pos e1_cell_supMaj_9 (by decide) (by decide) (z := z)
                              (by rw [abs_le]; constructor <;> (push_cast; linarith [h9, hz.2]))
      linarith
  -- (vi) Left-tail crossing: uTailProfile z < e1PolySup.eval z on [-3.3, -3.1]
  have hsup_left : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (-(31 / 10 : ℝ)),
      uTailProfile z < e1PolySup.eval z := by
    intro z hz
    have hut_mono : uTailProfile z ≤ uTailProfile (-(31 / 10 : ℝ)) :=
      uTailProfile_mono_ge_neg4 (a := z) (b := -(31 / 10 : ℝ)) (by linarith [hz.1]) hz.2
    have hrt : Real.sqrt ((-(31 / 10 : ℝ)) ^ 2 + 5) < 383 / 100 := by
      have hsq : Real.sqrt ((-(31 / 10 : ℝ)) ^ 2 + 5) ^ 2 < (383 / 100 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      have h1 : 0 ≤ Real.sqrt ((-(31 / 10 : ℝ)) ^ 2 + 5) := Real.sqrt_nonneg _
      nlinarith only [hsq, h1]
    have hut_hi : uTailProfile (-(31 / 10 : ℝ)) < 3186 / 10000 := by
      unfold uTailProfile
      linarith only [hrt]
    have hthr_eq : (e1LeftThr : ℝ) / (e1Scale : ℝ) = (3186 : ℝ) / 10000 := by
      unfold e1LeftThr e1MidUnit e1Scale; push_cast; norm_num
    have hpoly_gt : (3186 : ℝ) / 10000 < e1PolySup.eval z := by
      rw [e1_sup_eval_eq, ← hthr_eq]
      rcases le_or_gt z (-(16 / 5 : ℝ)) with h1 | h1
      · exact cell_gt_of_cert hSup_pos e1_cell_supLeft_0 (by decide) (by decide) (z := z)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hz.1, h1]))
      · exact cell_gt_of_cert hSup_pos e1_cell_supLeft_1 (by decide) (by decide) (z := z)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [h1, hz.2]))
    linarith only [hut_mono, hut_hi, hpoly_gt]
  -- (vii) Interior dominance: e1PolySup.eval z < uTailProfile z on [-2.1, 0.1]
  have hsup_mid : ∀ z ∈ Set.Icc (-(21 / 10 : ℝ)) (1 / 10 : ℝ),
      e1PolySup.eval z < uTailProfile z := by
    intro z hz
    rcases le_or_gt z (-1 : ℝ) with h1 | h1
    · have hut_mono : uTailProfile (-(21 / 10 : ℝ)) ≤ uTailProfile z :=
        uTailProfile_mono_ge_neg4 (a := -(21 / 10 : ℝ)) (b := z) (by norm_num) hz.1
      have hrt : (3 : ℝ) < Real.sqrt ((-(21 / 10 : ℝ)) ^ 2 + 5) := by
        have hsq : (3 : ℝ) ^ 2 < Real.sqrt ((-(21 / 10 : ℝ)) ^ 2 + 5) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          norm_num
        have h2 : 0 ≤ Real.sqrt ((-(21 / 10 : ℝ)) ^ 2 + 5) := Real.sqrt_nonneg _
        nlinarith only [hsq, h2]
      have hut_lo : (3618 : ℝ) / 10000 < uTailProfile (-(21 / 10 : ℝ)) := by
        unfold uTailProfile
        linarith only [hrt]
      have hthr_eq : (e1Mid0Thr : ℝ) / (e1Scale : ℝ) = (3618 : ℝ) / 10000 := by
        unfold e1Mid0Thr e1MidUnit e1Scale; push_cast; norm_num
      have hpoly_lt : e1PolySup.eval z < (3618 : ℝ) / 10000 := by
        rw [e1_sup_eval_eq, ← hthr_eq]
        exact cell_lt_of_cert hSup_pos e1_cell_supMid_0 (by decide) (by decide) (z := z)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [hz.1, h1]))
      linarith only [hut_mono, hut_lo, hpoly_lt]
    · have hut_mono : uTailProfile (-1 : ℝ) ≤ uTailProfile z :=
        uTailProfile_mono_ge_neg4 (a := (-1 : ℝ)) (b := z) (by norm_num) (le_of_lt h1)
      have hrt : (24 / 10 : ℝ) < Real.sqrt ((-1 : ℝ) ^ 2 + 5) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hut_lo : (5220 : ℝ) / 10000 < uTailProfile (-1 : ℝ) := by
        unfold uTailProfile
        linarith only [hrt]
      have hthr_eq : (e1Mid1Thr : ℝ) / (e1Scale : ℝ) = (5220 : ℝ) / 10000 := by
        unfold e1Mid1Thr e1MidUnit e1Scale; push_cast; norm_num
      have hpoly_lt : e1PolySup.eval z < (5220 : ℝ) / 10000 := by
        rw [e1_sup_eval_eq, ← hthr_eq]
        exact cell_lt_of_cert hSup_pos e1_cell_supMid_1 (by decide) (by decide) (z := z)
          (by rw [abs_le]; constructor <;> (push_cast; linarith [h1, hz.2]))
      linarith only [hut_mono, hut_lo, hpoly_lt]
  -- (viii) Global terminal envelope bracket for all m ≥ 95,001 and h ≤ m
  have hpad := e1_fixed_pad_33_div_10000_subset (N₀ := 95001) le_rfl
  have hbracket : ∀ {m h : ℕ}, 95001 ≤ m → h ≤ m →
      gluedLowerVal e1PolySub m h ≤ valAt h m ∧ valAt h m ≤ gluedUpperVal e1PolySup m h := by
    intro m h hm hle
    constructor
    · exact gluedLowerVal_le_valAt e1PolySub (N₀ := 95001) (by decide)
        (fun ξ hξ => hsub_M4 ξ (hpad.2.2 hξ))
        (fun ζ hζ => hsub_Mtime ζ ⟨hζ.1, by linarith [hζ.2]⟩)
        (fun ζ hζ => hsub_Mshift ζ ⟨hζ.1, by linarith [hζ.2]⟩)
        (fun z hz => by
          have hLz := hsub_L z ⟨hz.1, by linarith [hz.2]⟩
          simp only [Nat.cast_ofNat]
          linarith [hsub_err])
        (fun z hz => le_of_lt (hsub_dead z hz))
        (fun z hz => le_of_lt (hsub_ov z hz))
        hm hle
    · exact gluedUpperVal_ge_valAt e1PolySup (N₀ := 95001) (by decide)
        (fun ξ hξ => hsup_M4 ξ (hpad.2.1 hξ))
        hsup_Mtime
        hsup_Mshift
        (fun z hz => by
          have hLz := hsup_L z hz
          simp only [Nat.cast_ofNat]
          linarith [hsup_err])
        (fun z hz => le_of_lt (hsup_maj z hz))
        (fun z hz => le_of_lt (hsup_left z hz))
        (fun z hz => le_of_lt (hsup_mid z ⟨by linarith [hz.1], by linarith [hz.2]⟩))
        hm hle
  exact ⟨hsub_dead,
    ⟨(9211454 : ℝ) / 10 ^ 6, (15354390 : ℝ) / 10 ^ 6, (10352780 : ℝ) / 10 ^ 6,
      hsub_M4, hsub_Mtime, hsub_Mshift, hsub_err, hsub_L⟩,
    ⟨(57032980 : ℝ) / 10 ^ 6, (49139440 : ℝ) / 10 ^ 6, (49135667 : ℝ) / 10 ^ 6,
      hsup_M4, hsup_Mtime, hsup_Mshift, hsup_err, hsup_L⟩,
    hsub_ov, hsup_maj, hsup_left, hsup_mid, hbracket⟩

end ChowRobbins
