module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.Statement
public import HadamardCond.Main

@[expose] public section

namespace Constant23b

theorem c23b_lower_bound : (1 : ℝ) / 4 ≤ C23b :=
  HadamardCond.C23b_ge_quarter

theorem c23b_gt_5_div_23 : (5 : ℝ) / 23 < C23b :=
  HadamardCond.C23b_gt_5_div_23

theorem c23b_upper_bound : C23b ≤ 1 / 2 :=
  HadamardCond.C23b_le_half

end Constant23b
