/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.E1TaylorCore

/-!
# Zero-Mathlib Taylor-Shift Certificate Shard 2: Positive-Half Majorization `z < e1PolySup(z)`

Certifies the 10 Taylor-shift cells covering `[0, 3 / 2]` for `0 < e1PolySup(z) - z` at
`e1Scale = 10^35` via `decide +kernel`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

theorem e1_cell_supMaj_0 :
    0 < (cellBounds 3 16 3 16 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_1 :
    0 < (cellBounds 15 32 3 32 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_2 :
    0 < (cellBounds 39 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_3 :
    0 < (cellBounds 45 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_4 :
    0 < (cellBounds 51 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_5 :
    0 < (cellBounds 57 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_6 :
    0 < (cellBounds 63 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_7 :
    0 < (cellBounds 69 64 3 64 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_8 :
    0 < (cellBounds 39 32 3 32 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

theorem e1_cell_supMaj_9 :
    0 < (cellBounds 45 32 3 32 e1SupSubXBoxLo e1SupSubXBoxHi).1 := by
  decide +kernel

end ChowRobbins
