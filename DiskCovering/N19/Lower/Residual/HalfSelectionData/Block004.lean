module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block005
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block006
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block004
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨32, 1, .bounds ⟨GramData.Hexagon.Block005.half0096, GramData.Hexagon.Block005.half0096Geometry, HalfGeometryData.Hexagon.Block005.half0096, HalfGeometryData.Hexagon.Block005.half0096Plan⟩ ⟨GramData.Hexagon.Block005.half0097, GramData.Hexagon.Block005.half0097Geometry, HalfGeometryData.Hexagon.Block005.half0097, HalfGeometryData.Hexagon.Block005.half0097Plan⟩⟩, -- case0064
  ⟨32, 2, .bounds ⟨GramData.Hexagon.Block005.half0096, GramData.Hexagon.Block005.half0096Geometry, HalfGeometryData.Hexagon.Block005.half0096, HalfGeometryData.Hexagon.Block005.half0096Plan⟩ ⟨GramData.Hexagon.Block005.half0098, GramData.Hexagon.Block005.half0098Geometry, HalfGeometryData.Hexagon.Block005.half0098, HalfGeometryData.Hexagon.Block005.half0098Plan⟩⟩, -- case0065
  ⟨33, 1, .bounds ⟨GramData.Hexagon.Block005.half0099, GramData.Hexagon.Block005.half0099Geometry, HalfGeometryData.Hexagon.Block005.half0099, HalfGeometryData.Hexagon.Block005.half0099Plan⟩ ⟨GramData.Hexagon.Block005.half0100, GramData.Hexagon.Block005.half0100Geometry, HalfGeometryData.Hexagon.Block005.half0100, HalfGeometryData.Hexagon.Block005.half0100Plan⟩⟩, -- case0066
  ⟨33, 2, .bounds ⟨GramData.Hexagon.Block005.half0099, GramData.Hexagon.Block005.half0099Geometry, HalfGeometryData.Hexagon.Block005.half0099, HalfGeometryData.Hexagon.Block005.half0099Plan⟩ ⟨GramData.Hexagon.Block005.half0101, GramData.Hexagon.Block005.half0101Geometry, HalfGeometryData.Hexagon.Block005.half0101, HalfGeometryData.Hexagon.Block005.half0101Plan⟩⟩, -- case0067
  ⟨34, 1, .infeasible ⟨GramData.Hexagon.Block005.half0103, GramData.Hexagon.Block005.half0103Geometry, HalfGeometryData.Hexagon.Block005.half0103, HalfGeometryData.Hexagon.Block005.half0103Plan⟩⟩, -- case0068
  ⟨34, 2, .bounds ⟨GramData.Hexagon.Block005.half0102, GramData.Hexagon.Block005.half0102Geometry, HalfGeometryData.Hexagon.Block005.half0102, HalfGeometryData.Hexagon.Block005.half0102Plan⟩ ⟨GramData.Hexagon.Block005.half0104, GramData.Hexagon.Block005.half0104Geometry, HalfGeometryData.Hexagon.Block005.half0104, HalfGeometryData.Hexagon.Block005.half0104Plan⟩⟩, -- case0069
  ⟨35, 1, .bounds ⟨GramData.Hexagon.Block006.half0105, GramData.Hexagon.Block006.half0105Geometry, HalfGeometryData.Hexagon.Block006.half0105, HalfGeometryData.Hexagon.Block006.half0105Plan⟩ ⟨GramData.Hexagon.Block006.half0106, GramData.Hexagon.Block006.half0106Geometry, HalfGeometryData.Hexagon.Block006.half0106, HalfGeometryData.Hexagon.Block006.half0106Plan⟩⟩, -- case0070
  ⟨35, 2, .bounds ⟨GramData.Hexagon.Block006.half0105, GramData.Hexagon.Block006.half0105Geometry, HalfGeometryData.Hexagon.Block006.half0105, HalfGeometryData.Hexagon.Block006.half0105Plan⟩ ⟨GramData.Hexagon.Block006.half0107, GramData.Hexagon.Block006.half0107Geometry, HalfGeometryData.Hexagon.Block006.half0107, HalfGeometryData.Hexagon.Block006.half0107Plan⟩⟩, -- case0071
  ⟨36, 1, .bounds ⟨GramData.Hexagon.Block006.half0108, GramData.Hexagon.Block006.half0108Geometry, HalfGeometryData.Hexagon.Block006.half0108, HalfGeometryData.Hexagon.Block006.half0108Plan⟩ ⟨GramData.Hexagon.Block006.half0109, GramData.Hexagon.Block006.half0109Geometry, HalfGeometryData.Hexagon.Block006.half0109, HalfGeometryData.Hexagon.Block006.half0109Plan⟩⟩, -- case0072
  ⟨36, 2, .bounds ⟨GramData.Hexagon.Block006.half0108, GramData.Hexagon.Block006.half0108Geometry, HalfGeometryData.Hexagon.Block006.half0108, HalfGeometryData.Hexagon.Block006.half0108Plan⟩ ⟨GramData.Hexagon.Block006.half0110, GramData.Hexagon.Block006.half0110Geometry, HalfGeometryData.Hexagon.Block006.half0110, HalfGeometryData.Hexagon.Block006.half0110Plan⟩⟩, -- case0073
  ⟨37, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0111⟩, -- case0074
  ⟨37, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0111⟩, -- case0075
  ⟨38, 1, .bounds ⟨GramData.Hexagon.Block006.half0114, GramData.Hexagon.Block006.half0114Geometry, HalfGeometryData.Hexagon.Block006.half0114, HalfGeometryData.Hexagon.Block006.half0114Plan⟩ ⟨GramData.Hexagon.Block006.half0115, GramData.Hexagon.Block006.half0115Geometry, HalfGeometryData.Hexagon.Block006.half0115, HalfGeometryData.Hexagon.Block006.half0115Plan⟩⟩, -- case0076
  ⟨38, 2, .bounds ⟨GramData.Hexagon.Block006.half0114, GramData.Hexagon.Block006.half0114Geometry, HalfGeometryData.Hexagon.Block006.half0114, HalfGeometryData.Hexagon.Block006.half0114Plan⟩ ⟨GramData.Hexagon.Block006.half0116, GramData.Hexagon.Block006.half0116Geometry, HalfGeometryData.Hexagon.Block006.half0116, HalfGeometryData.Hexagon.Block006.half0116Plan⟩⟩, -- case0077
  ⟨39, 1, .bounds ⟨GramData.Hexagon.Block006.half0117, GramData.Hexagon.Block006.half0117Geometry, HalfGeometryData.Hexagon.Block006.half0117, HalfGeometryData.Hexagon.Block006.half0117Plan⟩ ⟨GramData.Hexagon.Block006.half0118, GramData.Hexagon.Block006.half0118Geometry, HalfGeometryData.Hexagon.Block006.half0118, HalfGeometryData.Hexagon.Block006.half0118Plan⟩⟩, -- case0078
  ⟨39, 2, .bounds ⟨GramData.Hexagon.Block006.half0117, GramData.Hexagon.Block006.half0117Geometry, HalfGeometryData.Hexagon.Block006.half0117, HalfGeometryData.Hexagon.Block006.half0117Plan⟩ ⟨GramData.Hexagon.Block006.half0119, GramData.Hexagon.Block006.half0119Geometry, HalfGeometryData.Hexagon.Block006.half0119, HalfGeometryData.Hexagon.Block006.half0119Plan⟩⟩ -- case0079
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block005.half0096_check, GramData.Hexagon.Block005.half0096_role_check,
    HalfGeometryData.Hexagon.Block005.half0096_check, HalfGeometryData.Hexagon.Block005.half0096_plan_check,
    GramData.Hexagon.Block005.half0097_check, GramData.Hexagon.Block005.half0097_role_check,
    HalfGeometryData.Hexagon.Block005.half0097_check, HalfGeometryData.Hexagon.Block005.half0097_plan_check,
    GramData.Hexagon.Block005.half0098_check, GramData.Hexagon.Block005.half0098_role_check,
    HalfGeometryData.Hexagon.Block005.half0098_check, HalfGeometryData.Hexagon.Block005.half0098_plan_check,
    GramData.Hexagon.Block005.half0099_check, GramData.Hexagon.Block005.half0099_role_check,
    HalfGeometryData.Hexagon.Block005.half0099_check, HalfGeometryData.Hexagon.Block005.half0099_plan_check,
    GramData.Hexagon.Block005.half0100_check, GramData.Hexagon.Block005.half0100_role_check,
    HalfGeometryData.Hexagon.Block005.half0100_check, HalfGeometryData.Hexagon.Block005.half0100_plan_check,
    GramData.Hexagon.Block005.half0101_check, GramData.Hexagon.Block005.half0101_role_check,
    HalfGeometryData.Hexagon.Block005.half0101_check, HalfGeometryData.Hexagon.Block005.half0101_plan_check,
    GramData.Hexagon.Block005.half0103_check, GramData.Hexagon.Block005.half0103_role_check,
    HalfGeometryData.Hexagon.Block005.half0103_check, HalfGeometryData.Hexagon.Block005.half0103_plan_check,
    GramData.Hexagon.Block005.half0102_check, GramData.Hexagon.Block005.half0102_role_check,
    HalfGeometryData.Hexagon.Block005.half0102_check, HalfGeometryData.Hexagon.Block005.half0102_plan_check,
    GramData.Hexagon.Block005.half0104_check, GramData.Hexagon.Block005.half0104_role_check,
    HalfGeometryData.Hexagon.Block005.half0104_check, HalfGeometryData.Hexagon.Block005.half0104_plan_check,
    GramData.Hexagon.Block006.half0105_check, GramData.Hexagon.Block006.half0105_role_check,
    HalfGeometryData.Hexagon.Block006.half0105_check, HalfGeometryData.Hexagon.Block006.half0105_plan_check,
    GramData.Hexagon.Block006.half0106_check, GramData.Hexagon.Block006.half0106_role_check,
    HalfGeometryData.Hexagon.Block006.half0106_check, HalfGeometryData.Hexagon.Block006.half0106_plan_check,
    GramData.Hexagon.Block006.half0107_check, GramData.Hexagon.Block006.half0107_role_check,
    HalfGeometryData.Hexagon.Block006.half0107_check, HalfGeometryData.Hexagon.Block006.half0107_plan_check,
    GramData.Hexagon.Block006.half0108_check, GramData.Hexagon.Block006.half0108_role_check,
    HalfGeometryData.Hexagon.Block006.half0108_check, HalfGeometryData.Hexagon.Block006.half0108_plan_check,
    GramData.Hexagon.Block006.half0109_check, GramData.Hexagon.Block006.half0109_role_check,
    HalfGeometryData.Hexagon.Block006.half0109_check, HalfGeometryData.Hexagon.Block006.half0109_plan_check,
    GramData.Hexagon.Block006.half0110_check, GramData.Hexagon.Block006.half0110_role_check,
    HalfGeometryData.Hexagon.Block006.half0110_check, HalfGeometryData.Hexagon.Block006.half0110_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0111_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0111_role_check,
    GramData.Hexagon.Block006.half0114_check, GramData.Hexagon.Block006.half0114_role_check,
    HalfGeometryData.Hexagon.Block006.half0114_check, HalfGeometryData.Hexagon.Block006.half0114_plan_check,
    GramData.Hexagon.Block006.half0115_check, GramData.Hexagon.Block006.half0115_role_check,
    HalfGeometryData.Hexagon.Block006.half0115_check, HalfGeometryData.Hexagon.Block006.half0115_plan_check,
    GramData.Hexagon.Block006.half0116_check, GramData.Hexagon.Block006.half0116_role_check,
    HalfGeometryData.Hexagon.Block006.half0116_check, HalfGeometryData.Hexagon.Block006.half0116_plan_check,
    GramData.Hexagon.Block006.half0117_check, GramData.Hexagon.Block006.half0117_role_check,
    HalfGeometryData.Hexagon.Block006.half0117_check, HalfGeometryData.Hexagon.Block006.half0117_plan_check,
    GramData.Hexagon.Block006.half0118_check, GramData.Hexagon.Block006.half0118_role_check,
    HalfGeometryData.Hexagon.Block006.half0118_check, HalfGeometryData.Hexagon.Block006.half0118_plan_check,
    GramData.Hexagon.Block006.half0119_check, GramData.Hexagon.Block006.half0119_role_check,
    HalfGeometryData.Hexagon.Block006.half0119_check, HalfGeometryData.Hexagon.Block006.half0119_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block004
