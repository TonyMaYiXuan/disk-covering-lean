module

public import DiskCovering.N19.Lower.Residual.HalfActual
public import DiskCovering.N19.Lower.Residual.CentralActual
public import DiskCovering.N19.Lower.Residual.CentralPlaneActual

@[expose] public section

/-!
The actual six-inner-point outlet.  The four ORIGINAL III faces select
the central or path role; both actual geometric branches then contradict
the original six-owner responsibility resource.  Every finite check is
supplied by its actual discrete data, not by an argument of this theorem.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.Actual

open Classification.Model

theorem hexagon : HexagonGoal := by
  intro base ρ raw filled hhex
  obtain ⟨role⟩ := Classification.HexagonFaces.classify raw filled hhex.2.2.1
  by_cases hkind : role.kind = .central
  · exact DiskCovering.N19.Lower.Residual.Hexagon.CentralActual.exclude DiskCovering.N19.Lower.Residual.Hexagon.CentralPlaneActual.local_bound base raw filled hhex role hkind
  · exact DiskCovering.N19.Lower.Residual.Hexagon.HalfActual.exclude_noncentral base hhex role hkind

end DiskCovering.N19.Lower.Residual.Hexagon.Actual
