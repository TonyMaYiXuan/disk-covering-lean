module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block039
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block027
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨216, 1, .bounds ⟨GramData.Block039.half0648, GramData.Block039.half0648Geometry, HalfGeometryData.Block039.half0648, HalfGeometryData.Block039.half0648Plan⟩ ⟨GramData.Block039.half0649, GramData.Block039.half0649Geometry, HalfGeometryData.Block039.half0649, HalfGeometryData.Block039.half0649Plan⟩⟩, -- case0432
  ⟨216, 2, .bounds ⟨GramData.Block039.half0648, GramData.Block039.half0648Geometry, HalfGeometryData.Block039.half0648, HalfGeometryData.Block039.half0648Plan⟩ ⟨GramData.Block039.half0650, GramData.Block039.half0650Geometry, HalfGeometryData.Block039.half0650, HalfGeometryData.Block039.half0650Plan⟩⟩ -- case0433
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block039.half0648_check, GramData.Block039.half0648_role_check,
    HalfGeometryData.Block039.half0648_check, HalfGeometryData.Block039.half0648_plan_check,
    GramData.Block039.half0649_check, GramData.Block039.half0649_role_check,
    HalfGeometryData.Block039.half0649_check, HalfGeometryData.Block039.half0649_plan_check,
    GramData.Block039.half0650_check, GramData.Block039.half0650_role_check,
    HalfGeometryData.Block039.half0650_check, HalfGeometryData.Block039.half0650_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block027
