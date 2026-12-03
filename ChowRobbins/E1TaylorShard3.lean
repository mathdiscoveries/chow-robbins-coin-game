/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.E1TaylorCore

/-!
# Zero-Mathlib Taylor-Shift Certificate Shard 3: Left-Tail Crossing & Interior `uTailProfile` Comparison

Certifies the 4 Taylor-shift cells for `uTailProfile < e1PolySup` on `[-3.3, -3.1]` (2 cells)
and `e1PolySup < uTailProfile` on `[-2.1, 0.1]` (2 cells) at `e1Scale = 10^35` via `decide +kernel`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

theorem e1_cell_supLeft_0 :
    e1LeftThr < (cellBounds (-13) 4 1 20 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

theorem e1_cell_supLeft_1 :
    e1LeftThr < (cellBounds (-63) 20 1 20 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMid_0 :
    (cellBounds (-31) 20 11 20 e1SupBoxLo e1SupBoxHi).2 < e1Mid0Thr := by
  decide +kernel

theorem e1_cell_supMid_1 :
    (cellBounds (-9) 20 11 20 e1SupBoxLo e1SupBoxHi).2 < e1Mid1Thr := by
  decide +kernel

end ChowRobbins
