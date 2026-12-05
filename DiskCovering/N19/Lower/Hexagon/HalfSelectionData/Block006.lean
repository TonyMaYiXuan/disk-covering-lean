module

public import DiskCovering.N19.Lower.Hexagon.EmptyHalfData
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block008
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block009
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block006
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨48, 1, .bounds ⟨GramData.Block008.half0144, GramData.Block008.half0144Geometry, HalfGeometryData.Block008.half0144, HalfGeometryData.Block008.half0144Plan⟩ ⟨GramData.Block008.half0145, GramData.Block008.half0145Geometry, HalfGeometryData.Block008.half0145, HalfGeometryData.Block008.half0145Plan⟩⟩, -- case0096
  ⟨48, 2, .bounds ⟨GramData.Block008.half0144, GramData.Block008.half0144Geometry, HalfGeometryData.Block008.half0144, HalfGeometryData.Block008.half0144Plan⟩ ⟨GramData.Block008.half0146, GramData.Block008.half0146Geometry, HalfGeometryData.Block008.half0146, HalfGeometryData.Block008.half0146Plan⟩⟩, -- case0097
  ⟨49, 1, .bounds ⟨GramData.Block008.half0147, GramData.Block008.half0147Geometry, HalfGeometryData.Block008.half0147, HalfGeometryData.Block008.half0147Plan⟩ ⟨GramData.Block008.half0148, GramData.Block008.half0148Geometry, HalfGeometryData.Block008.half0148, HalfGeometryData.Block008.half0148Plan⟩⟩, -- case0098
  ⟨49, 2, .bounds ⟨GramData.Block008.half0147, GramData.Block008.half0147Geometry, HalfGeometryData.Block008.half0147, HalfGeometryData.Block008.half0147Plan⟩ ⟨GramData.Block008.half0149, GramData.Block008.half0149Geometry, HalfGeometryData.Block008.half0149, HalfGeometryData.Block008.half0149Plan⟩⟩, -- case0099
  ⟨50, 1, .bounds ⟨GramData.Block008.half0150, GramData.Block008.half0150Geometry, HalfGeometryData.Block008.half0150, HalfGeometryData.Block008.half0150Plan⟩ ⟨GramData.Block008.half0151, GramData.Block008.half0151Geometry, HalfGeometryData.Block008.half0151, HalfGeometryData.Block008.half0151Plan⟩⟩, -- case0100
  ⟨50, 2, .bounds ⟨GramData.Block008.half0150, GramData.Block008.half0150Geometry, HalfGeometryData.Block008.half0150, HalfGeometryData.Block008.half0150Plan⟩ ⟨GramData.Block008.half0152, GramData.Block008.half0152Geometry, HalfGeometryData.Block008.half0152, HalfGeometryData.Block008.half0152Plan⟩⟩, -- case0101
  ⟨51, 1, .bounds ⟨GramData.Block008.half0153, GramData.Block008.half0153Geometry, HalfGeometryData.Block008.half0153, HalfGeometryData.Block008.half0153Plan⟩ ⟨GramData.Block008.half0154, GramData.Block008.half0154Geometry, HalfGeometryData.Block008.half0154, HalfGeometryData.Block008.half0154Plan⟩⟩, -- case0102
  ⟨51, 2, .bounds ⟨GramData.Block008.half0153, GramData.Block008.half0153Geometry, HalfGeometryData.Block008.half0153, HalfGeometryData.Block008.half0153Plan⟩ ⟨GramData.Block008.half0155, GramData.Block008.half0155Geometry, HalfGeometryData.Block008.half0155, HalfGeometryData.Block008.half0155Plan⟩⟩, -- case0103
  ⟨52, 1, .empty EmptyHalfData.empty0156⟩, -- case0104
  ⟨52, 2, .empty EmptyHalfData.empty0156⟩, -- case0105
  ⟨53, 1, .empty EmptyHalfData.empty0159⟩, -- case0106
  ⟨53, 2, .empty EmptyHalfData.empty0159⟩, -- case0107
  ⟨54, 1, .bounds ⟨GramData.Block009.half0162, GramData.Block009.half0162Geometry, HalfGeometryData.Block009.half0162, HalfGeometryData.Block009.half0162Plan⟩ ⟨GramData.Block009.half0163, GramData.Block009.half0163Geometry, HalfGeometryData.Block009.half0163, HalfGeometryData.Block009.half0163Plan⟩⟩, -- case0108
  ⟨54, 2, .bounds ⟨GramData.Block009.half0162, GramData.Block009.half0162Geometry, HalfGeometryData.Block009.half0162, HalfGeometryData.Block009.half0162Plan⟩ ⟨GramData.Block009.half0164, GramData.Block009.half0164Geometry, HalfGeometryData.Block009.half0164, HalfGeometryData.Block009.half0164Plan⟩⟩, -- case0109
  ⟨55, 1, .bounds ⟨GramData.Block009.half0165, GramData.Block009.half0165Geometry, HalfGeometryData.Block009.half0165, HalfGeometryData.Block009.half0165Plan⟩ ⟨GramData.Block009.half0166, GramData.Block009.half0166Geometry, HalfGeometryData.Block009.half0166, HalfGeometryData.Block009.half0166Plan⟩⟩, -- case0110
  ⟨55, 2, .bounds ⟨GramData.Block009.half0165, GramData.Block009.half0165Geometry, HalfGeometryData.Block009.half0165, HalfGeometryData.Block009.half0165Plan⟩ ⟨GramData.Block009.half0167, GramData.Block009.half0167Geometry, HalfGeometryData.Block009.half0167, HalfGeometryData.Block009.half0167Plan⟩⟩ -- case0111
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block008.half0144_check, GramData.Block008.half0144_role_check,
    HalfGeometryData.Block008.half0144_check, HalfGeometryData.Block008.half0144_plan_check,
    GramData.Block008.half0145_check, GramData.Block008.half0145_role_check,
    HalfGeometryData.Block008.half0145_check, HalfGeometryData.Block008.half0145_plan_check,
    GramData.Block008.half0146_check, GramData.Block008.half0146_role_check,
    HalfGeometryData.Block008.half0146_check, HalfGeometryData.Block008.half0146_plan_check,
    GramData.Block008.half0147_check, GramData.Block008.half0147_role_check,
    HalfGeometryData.Block008.half0147_check, HalfGeometryData.Block008.half0147_plan_check,
    GramData.Block008.half0148_check, GramData.Block008.half0148_role_check,
    HalfGeometryData.Block008.half0148_check, HalfGeometryData.Block008.half0148_plan_check,
    GramData.Block008.half0149_check, GramData.Block008.half0149_role_check,
    HalfGeometryData.Block008.half0149_check, HalfGeometryData.Block008.half0149_plan_check,
    GramData.Block008.half0150_check, GramData.Block008.half0150_role_check,
    HalfGeometryData.Block008.half0150_check, HalfGeometryData.Block008.half0150_plan_check,
    GramData.Block008.half0151_check, GramData.Block008.half0151_role_check,
    HalfGeometryData.Block008.half0151_check, HalfGeometryData.Block008.half0151_plan_check,
    GramData.Block008.half0152_check, GramData.Block008.half0152_role_check,
    HalfGeometryData.Block008.half0152_check, HalfGeometryData.Block008.half0152_plan_check,
    GramData.Block008.half0153_check, GramData.Block008.half0153_role_check,
    HalfGeometryData.Block008.half0153_check, HalfGeometryData.Block008.half0153_plan_check,
    GramData.Block008.half0154_check, GramData.Block008.half0154_role_check,
    HalfGeometryData.Block008.half0154_check, HalfGeometryData.Block008.half0154_plan_check,
    GramData.Block008.half0155_check, GramData.Block008.half0155_role_check,
    HalfGeometryData.Block008.half0155_check, HalfGeometryData.Block008.half0155_plan_check,
    EmptyHalfData.empty0156_check, EmptyHalfData.empty0156_role_check,
    EmptyHalfData.empty0159_check, EmptyHalfData.empty0159_role_check,
    GramData.Block009.half0162_check, GramData.Block009.half0162_role_check,
    HalfGeometryData.Block009.half0162_check, HalfGeometryData.Block009.half0162_plan_check,
    GramData.Block009.half0163_check, GramData.Block009.half0163_role_check,
    HalfGeometryData.Block009.half0163_check, HalfGeometryData.Block009.half0163_plan_check,
    GramData.Block009.half0164_check, GramData.Block009.half0164_role_check,
    HalfGeometryData.Block009.half0164_check, HalfGeometryData.Block009.half0164_plan_check,
    GramData.Block009.half0165_check, GramData.Block009.half0165_role_check,
    HalfGeometryData.Block009.half0165_check, HalfGeometryData.Block009.half0165_plan_check,
    GramData.Block009.half0166_check, GramData.Block009.half0166_role_check,
    HalfGeometryData.Block009.half0166_check, HalfGeometryData.Block009.half0166_plan_check,
    GramData.Block009.half0167_check, GramData.Block009.half0167_role_check,
    HalfGeometryData.Block009.half0167_check, HalfGeometryData.Block009.half0167_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block006
