/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.E1TaylorCore

/-!
# Zero-Mathlib Taylor-Shift Certificate Shard 0: Derivative, Time, & Shift Caps

Certifies the 8 negative-half-interval Taylor-shift cells bounding `p^(4)`, `p_time`, and
`p_shift` for `e1PolySup` and `e1PolySub` at `e1Scale = 10^35` via `decide +kernel`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

theorem e1_cell_supD4_0 :
    cellAbsLe (-67) 40 67 40 e1SupD4BoxLo e1SupD4BoxHi e1M4SupCap = true := by
  decide +kernel

theorem e1_cell_supTime_0 :
    cellAbsLe (-33) 20 33 20 e1SupTimeBoxLo e1SupTimeBoxHi e1MtSupCap = true := by
  decide +kernel

theorem e1_cell_supShift_0 :
    cellAbsLe (-33) 20 33 20 e1SupShiftBoxLo e1SupShiftBoxHi e1MsSupCap = true := by
  decide +kernel

theorem e1_cell_subD4_0 :
    cellAbsLe (-63) 40 63 40 e1SubD4BoxLo e1SubD4BoxHi e1M4SubCap = true := by
  decide +kernel

theorem e1_cell_subTime_0 :
    cellAbsLe (-93) 40 31 40 e1SubTimeBoxLo e1SubTimeBoxHi e1MtSubCap = true := by
  decide +kernel

theorem e1_cell_subTime_1 :
    cellAbsLe (-31) 40 31 40 e1SubTimeBoxLo e1SubTimeBoxHi e1MtSubCap = true := by
  decide +kernel

theorem e1_cell_subShift_0 :
    cellAbsLe (-93) 40 31 40 e1SubShiftBoxLo e1SubShiftBoxHi e1MsSubCap = true := by
  decide +kernel

theorem e1_cell_subShift_1 :
    cellAbsLe (-31) 40 31 40 e1SubShiftBoxLo e1SubShiftBoxHi e1MsSubCap = true := by
  decide +kernel

end ChowRobbins
