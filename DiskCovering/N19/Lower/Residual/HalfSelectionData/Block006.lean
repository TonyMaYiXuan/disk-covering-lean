module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block008
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block009
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block006
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨48, 1, .bounds ⟨GramData.Hexagon.Block008.half0144, GramData.Hexagon.Block008.half0144Geometry, HalfGeometryData.Hexagon.Block008.half0144, HalfGeometryData.Hexagon.Block008.half0144Plan⟩ ⟨GramData.Hexagon.Block008.half0145, GramData.Hexagon.Block008.half0145Geometry, HalfGeometryData.Hexagon.Block008.half0145, HalfGeometryData.Hexagon.Block008.half0145Plan⟩⟩, -- case0096
  ⟨48, 2, .bounds ⟨GramData.Hexagon.Block008.half0144, GramData.Hexagon.Block008.half0144Geometry, HalfGeometryData.Hexagon.Block008.half0144, HalfGeometryData.Hexagon.Block008.half0144Plan⟩ ⟨GramData.Hexagon.Block008.half0146, GramData.Hexagon.Block008.half0146Geometry, HalfGeometryData.Hexagon.Block008.half0146, HalfGeometryData.Hexagon.Block008.half0146Plan⟩⟩, -- case0097
  ⟨49, 1, .bounds ⟨GramData.Hexagon.Block008.half0147, GramData.Hexagon.Block008.half0147Geometry, HalfGeometryData.Hexagon.Block008.half0147, HalfGeometryData.Hexagon.Block008.half0147Plan⟩ ⟨GramData.Hexagon.Block008.half0148, GramData.Hexagon.Block008.half0148Geometry, HalfGeometryData.Hexagon.Block008.half0148, HalfGeometryData.Hexagon.Block008.half0148Plan⟩⟩, -- case0098
  ⟨49, 2, .bounds ⟨GramData.Hexagon.Block008.half0147, GramData.Hexagon.Block008.half0147Geometry, HalfGeometryData.Hexagon.Block008.half0147, HalfGeometryData.Hexagon.Block008.half0147Plan⟩ ⟨GramData.Hexagon.Block008.half0149, GramData.Hexagon.Block008.half0149Geometry, HalfGeometryData.Hexagon.Block008.half0149, HalfGeometryData.Hexagon.Block008.half0149Plan⟩⟩, -- case0099
  ⟨50, 1, .bounds ⟨GramData.Hexagon.Block008.half0150, GramData.Hexagon.Block008.half0150Geometry, HalfGeometryData.Hexagon.Block008.half0150, HalfGeometryData.Hexagon.Block008.half0150Plan⟩ ⟨GramData.Hexagon.Block008.half0151, GramData.Hexagon.Block008.half0151Geometry, HalfGeometryData.Hexagon.Block008.half0151, HalfGeometryData.Hexagon.Block008.half0151Plan⟩⟩, -- case0100
  ⟨50, 2, .bounds ⟨GramData.Hexagon.Block008.half0150, GramData.Hexagon.Block008.half0150Geometry, HalfGeometryData.Hexagon.Block008.half0150, HalfGeometryData.Hexagon.Block008.half0150Plan⟩ ⟨GramData.Hexagon.Block008.half0152, GramData.Hexagon.Block008.half0152Geometry, HalfGeometryData.Hexagon.Block008.half0152, HalfGeometryData.Hexagon.Block008.half0152Plan⟩⟩, -- case0101
  ⟨51, 1, .bounds ⟨GramData.Hexagon.Block008.half0153, GramData.Hexagon.Block008.half0153Geometry, HalfGeometryData.Hexagon.Block008.half0153, HalfGeometryData.Hexagon.Block008.half0153Plan⟩ ⟨GramData.Hexagon.Block008.half0154, GramData.Hexagon.Block008.half0154Geometry, HalfGeometryData.Hexagon.Block008.half0154, HalfGeometryData.Hexagon.Block008.half0154Plan⟩⟩, -- case0102
  ⟨51, 2, .bounds ⟨GramData.Hexagon.Block008.half0153, GramData.Hexagon.Block008.half0153Geometry, HalfGeometryData.Hexagon.Block008.half0153, HalfGeometryData.Hexagon.Block008.half0153Plan⟩ ⟨GramData.Hexagon.Block008.half0155, GramData.Hexagon.Block008.half0155Geometry, HalfGeometryData.Hexagon.Block008.half0155, HalfGeometryData.Hexagon.Block008.half0155Plan⟩⟩, -- case0103
  ⟨52, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0156⟩, -- case0104
  ⟨52, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0156⟩, -- case0105
  ⟨53, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0159⟩, -- case0106
  ⟨53, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0159⟩, -- case0107
  ⟨54, 1, .bounds ⟨GramData.Hexagon.Block009.half0162, GramData.Hexagon.Block009.half0162Geometry, HalfGeometryData.Hexagon.Block009.half0162, HalfGeometryData.Hexagon.Block009.half0162Plan⟩ ⟨GramData.Hexagon.Block009.half0163, GramData.Hexagon.Block009.half0163Geometry, HalfGeometryData.Hexagon.Block009.half0163, HalfGeometryData.Hexagon.Block009.half0163Plan⟩⟩, -- case0108
  ⟨54, 2, .bounds ⟨GramData.Hexagon.Block009.half0162, GramData.Hexagon.Block009.half0162Geometry, HalfGeometryData.Hexagon.Block009.half0162, HalfGeometryData.Hexagon.Block009.half0162Plan⟩ ⟨GramData.Hexagon.Block009.half0164, GramData.Hexagon.Block009.half0164Geometry, HalfGeometryData.Hexagon.Block009.half0164, HalfGeometryData.Hexagon.Block009.half0164Plan⟩⟩, -- case0109
  ⟨55, 1, .bounds ⟨GramData.Hexagon.Block009.half0165, GramData.Hexagon.Block009.half0165Geometry, HalfGeometryData.Hexagon.Block009.half0165, HalfGeometryData.Hexagon.Block009.half0165Plan⟩ ⟨GramData.Hexagon.Block009.half0166, GramData.Hexagon.Block009.half0166Geometry, HalfGeometryData.Hexagon.Block009.half0166, HalfGeometryData.Hexagon.Block009.half0166Plan⟩⟩, -- case0110
  ⟨55, 2, .bounds ⟨GramData.Hexagon.Block009.half0165, GramData.Hexagon.Block009.half0165Geometry, HalfGeometryData.Hexagon.Block009.half0165, HalfGeometryData.Hexagon.Block009.half0165Plan⟩ ⟨GramData.Hexagon.Block009.half0167, GramData.Hexagon.Block009.half0167Geometry, HalfGeometryData.Hexagon.Block009.half0167, HalfGeometryData.Hexagon.Block009.half0167Plan⟩⟩ -- case0111
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block008.half0144_check, GramData.Hexagon.Block008.half0144_role_check,
    HalfGeometryData.Hexagon.Block008.half0144_check, HalfGeometryData.Hexagon.Block008.half0144_plan_check,
    GramData.Hexagon.Block008.half0145_check, GramData.Hexagon.Block008.half0145_role_check,
    HalfGeometryData.Hexagon.Block008.half0145_check, HalfGeometryData.Hexagon.Block008.half0145_plan_check,
    GramData.Hexagon.Block008.half0146_check, GramData.Hexagon.Block008.half0146_role_check,
    HalfGeometryData.Hexagon.Block008.half0146_check, HalfGeometryData.Hexagon.Block008.half0146_plan_check,
    GramData.Hexagon.Block008.half0147_check, GramData.Hexagon.Block008.half0147_role_check,
    HalfGeometryData.Hexagon.Block008.half0147_check, HalfGeometryData.Hexagon.Block008.half0147_plan_check,
    GramData.Hexagon.Block008.half0148_check, GramData.Hexagon.Block008.half0148_role_check,
    HalfGeometryData.Hexagon.Block008.half0148_check, HalfGeometryData.Hexagon.Block008.half0148_plan_check,
    GramData.Hexagon.Block008.half0149_check, GramData.Hexagon.Block008.half0149_role_check,
    HalfGeometryData.Hexagon.Block008.half0149_check, HalfGeometryData.Hexagon.Block008.half0149_plan_check,
    GramData.Hexagon.Block008.half0150_check, GramData.Hexagon.Block008.half0150_role_check,
    HalfGeometryData.Hexagon.Block008.half0150_check, HalfGeometryData.Hexagon.Block008.half0150_plan_check,
    GramData.Hexagon.Block008.half0151_check, GramData.Hexagon.Block008.half0151_role_check,
    HalfGeometryData.Hexagon.Block008.half0151_check, HalfGeometryData.Hexagon.Block008.half0151_plan_check,
    GramData.Hexagon.Block008.half0152_check, GramData.Hexagon.Block008.half0152_role_check,
    HalfGeometryData.Hexagon.Block008.half0152_check, HalfGeometryData.Hexagon.Block008.half0152_plan_check,
    GramData.Hexagon.Block008.half0153_check, GramData.Hexagon.Block008.half0153_role_check,
    HalfGeometryData.Hexagon.Block008.half0153_check, HalfGeometryData.Hexagon.Block008.half0153_plan_check,
    GramData.Hexagon.Block008.half0154_check, GramData.Hexagon.Block008.half0154_role_check,
    HalfGeometryData.Hexagon.Block008.half0154_check, HalfGeometryData.Hexagon.Block008.half0154_plan_check,
    GramData.Hexagon.Block008.half0155_check, GramData.Hexagon.Block008.half0155_role_check,
    HalfGeometryData.Hexagon.Block008.half0155_check, HalfGeometryData.Hexagon.Block008.half0155_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0156_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0156_role_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0159_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0159_role_check,
    GramData.Hexagon.Block009.half0162_check, GramData.Hexagon.Block009.half0162_role_check,
    HalfGeometryData.Hexagon.Block009.half0162_check, HalfGeometryData.Hexagon.Block009.half0162_plan_check,
    GramData.Hexagon.Block009.half0163_check, GramData.Hexagon.Block009.half0163_role_check,
    HalfGeometryData.Hexagon.Block009.half0163_check, HalfGeometryData.Hexagon.Block009.half0163_plan_check,
    GramData.Hexagon.Block009.half0164_check, GramData.Hexagon.Block009.half0164_role_check,
    HalfGeometryData.Hexagon.Block009.half0164_check, HalfGeometryData.Hexagon.Block009.half0164_plan_check,
    GramData.Hexagon.Block009.half0165_check, GramData.Hexagon.Block009.half0165_role_check,
    HalfGeometryData.Hexagon.Block009.half0165_check, HalfGeometryData.Hexagon.Block009.half0165_plan_check,
    GramData.Hexagon.Block009.half0166_check, GramData.Hexagon.Block009.half0166_role_check,
    HalfGeometryData.Hexagon.Block009.half0166_check, HalfGeometryData.Hexagon.Block009.half0166_plan_check,
    GramData.Hexagon.Block009.half0167_check, GramData.Hexagon.Block009.half0167_role_check,
    HalfGeometryData.Hexagon.Block009.half0167_check, HalfGeometryData.Hexagon.Block009.half0167_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block006
