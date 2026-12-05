module

public import DiskCovering.N24.Root.Isolation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DiskCovering.N24
noncomputable section

def centersAt (z : Root.Vector) (i : Fin 24) : Point :=
  ((Root.centerExpr i).1.eval z,(Root.centerExpr i).2.eval z)

def centers : Fin 24 → Point := centersAt Root.exactRoot

def radius : ℝ := Real.sqrt (Root.exactRoot 23)

noncomputable abbrev ExprAtConstraint (i : Fin 18) : ℝ := (Root.constraints i).eval Root.exactRoot

theorem squared_radius_pos : 0 < Root.exactRoot 23 := by
  have h : 0 < Root.seed 23 - Root.boxRadius := by decide +kernel
  have hh : 0 < (Root.seed 23 : ℝ) - Root.boxRadius := by exact_mod_cast h
  exact hh.trans_le (Root.coordinate_bounds 23).1

theorem radius_pos : 0 < radius := Real.sqrt_pos.mpr squared_radius_pos

theorem radius_sq : radius^2 = Root.exactRoot 23 := Real.sq_sqrt squared_radius_pos.le

theorem radius_lt_upper : radius < (245301651 : ℝ)/1000000000 := by
  have h : Root.seed 23 + Root.boxRadius < (245301651 : ℚ)^2 / 1000000000^2 := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hh
  have t := (Root.coordinate_bounds 23).2.trans_lt hh
  nlinarith [radius_sq, radius_pos]

theorem rattler_center : centers 2 = (9/20,0) := by
  have h : Root.centerExpr (2 : Fin 24) = (.const (9/20), .const 0) := by decide +kernel
  unfold centers centersAt
  rw [h]
  norm_num [Root.Expr.eval]

end
end DiskCovering.N24
