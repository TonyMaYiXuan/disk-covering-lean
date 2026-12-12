module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block039
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block027
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨216, 1, .bounds ⟨GramData.Hexagon.Block039.half0648, GramData.Hexagon.Block039.half0648Geometry, HalfGeometryData.Hexagon.Block039.half0648, HalfGeometryData.Hexagon.Block039.half0648Plan⟩ ⟨GramData.Hexagon.Block039.half0649, GramData.Hexagon.Block039.half0649Geometry, HalfGeometryData.Hexagon.Block039.half0649, HalfGeometryData.Hexagon.Block039.half0649Plan⟩⟩, -- case0432
  ⟨216, 2, .bounds ⟨GramData.Hexagon.Block039.half0648, GramData.Hexagon.Block039.half0648Geometry, HalfGeometryData.Hexagon.Block039.half0648, HalfGeometryData.Hexagon.Block039.half0648Plan⟩ ⟨GramData.Hexagon.Block039.half0650, GramData.Hexagon.Block039.half0650Geometry, HalfGeometryData.Hexagon.Block039.half0650, HalfGeometryData.Hexagon.Block039.half0650Plan⟩⟩ -- case0433
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block039.half0648_check, GramData.Hexagon.Block039.half0648_role_check,
    HalfGeometryData.Hexagon.Block039.half0648_check, HalfGeometryData.Hexagon.Block039.half0648_plan_check,
    GramData.Hexagon.Block039.half0649_check, GramData.Hexagon.Block039.half0649_role_check,
    HalfGeometryData.Hexagon.Block039.half0649_check, HalfGeometryData.Hexagon.Block039.half0649_plan_check,
    GramData.Hexagon.Block039.half0650_check, GramData.Hexagon.Block039.half0650_role_check,
    HalfGeometryData.Hexagon.Block039.half0650_check, HalfGeometryData.Hexagon.Block039.half0650_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block027
