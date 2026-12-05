module

public import DiskCovering.N19.Lower.Hexagon.HalfActual
public import DiskCovering.N19.Lower.Hexagon.CentralActual
public import DiskCovering.N19.Lower.Hexagon.CentralPlaneActual

@[expose] public section

/-!
The actual six-inner-point outlet.  The four ORIGINAL III faces select
the central or path role; both actual geometric branches then contradict
the original six-owner responsibility resource.  Every finite check is
supplied by its actual discrete data, not by an argument of this theorem.
-/

namespace DiskCovering.N19.Hexagon.Actual

open DiskCovering.N19.Model Classification

theorem hexagon : HexagonGoal := by
  intro base ρ raw filled hhex
  obtain ⟨role⟩ := HexagonFaces.classify raw filled hhex.2.2.1
  by_cases hkind : role.kind = .central
  · exact CentralActual.exclude CentralPlaneActual.local_bound base raw filled hhex role hkind
  · exact HalfActual.exclude_noncentral base hhex role hkind

end DiskCovering.N19.Hexagon.Actual
