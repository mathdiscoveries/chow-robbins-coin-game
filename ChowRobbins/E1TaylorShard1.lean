/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.E1TaylorCore

/-!
# Zero-Mathlib Taylor-Shift Certificate Shard 1: Dead-Zone, Overshoot, & Negative Majorization

Certifies the 6 Taylor-shift cells for `e1PolySub < 0` on `[-3.2, -3.0]`, `e1PolySub(z) < z`
on `[0.84, 0.85]`, and `0 < e1PolySup` on `[-3.3, 0]` at `e1Scale = 10^35` via `decide +kernel`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

theorem e1_cell_subDead_0 :
    (cellBounds (-31) 10 1 10 e1SubBoxLo e1SubBoxHi).2 < 0 := by
  decide +kernel

theorem e1_cell_subOv_0 :
    (cellBounds 169 200 1 200 e1SubSubXBoxLo e1SubSubXBoxHi).2 < 0 := by
  decide +kernel

theorem e1_cell_supPos_0 :
    0 < (cellBounds (-99) 32 33 160 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

theorem e1_cell_supPos_1 :
    0 < (cellBounds (-429) 160 33 160 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

theorem e1_cell_supPos_2 :
    0 < (cellBounds (-33) 16 33 80 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

theorem e1_cell_supPos_3 :
    0 < (cellBounds (-33) 40 33 40 e1SupBoxLo e1SupBoxHi).1 := by
  decide +kernel

end ChowRobbins
