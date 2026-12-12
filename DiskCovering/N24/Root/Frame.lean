module

public import DiskCovering.N24.Root.Isolation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DiskCovering.N24.Root
noncomputable section

def centersAt (z : Root.Vector) (i : Fin 24) : Point :=
  ((centerExpr i).1.eval z, (centerExpr i).2.eval z)

def centers : Fin 24 → Point := centersAt exactRoot

def radius : ℝ := Real.sqrt (exactRoot 23)

noncomputable abbrev ExprAtConstraint (i : Fin 18) : ℝ := (constraints i).eval exactRoot

theorem squared_radius_pos : 0 < exactRoot 23 := by
  have h : 0 < seed 23 - boxRadius := by decide +kernel
  have hh : 0 < (seed 23 : ℝ) - boxRadius := by exact_mod_cast h
  exact hh.trans_le (coordinate_bounds 23).1

theorem radius_pos : 0 < radius := Real.sqrt_pos.mpr squared_radius_pos

theorem radius_sq : radius^2 = exactRoot 23 := Real.sq_sqrt squared_radius_pos.le

theorem radius_lt_upper : radius < (245301651 : ℝ)/1000000000 := by
  have h : seed 23 + boxRadius < (245301651 : ℚ)^2 / 1000000000^2 := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hh
  have t := (coordinate_bounds 23).2.trans_lt hh
  nlinarith [radius_sq, radius_pos]

theorem rattler_center : centers 2 = (9/20, 0) := by
  have h : centerExpr (2 : Fin 24) = (.const (9/20), .const 0) := by decide +kernel
  unfold centers centersAt
  rw [h]
  norm_num [Expr.eval]

end
end DiskCovering.N24.Root
