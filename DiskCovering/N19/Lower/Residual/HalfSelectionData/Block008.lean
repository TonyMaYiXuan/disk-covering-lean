module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block010
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block011
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block012
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block008
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨64, 1, .bounds ⟨GramData.Hexagon.Block010.half0192, GramData.Hexagon.Block010.half0192Geometry, HalfGeometryData.Hexagon.Block010.half0192, HalfGeometryData.Hexagon.Block010.half0192Plan⟩ ⟨GramData.Hexagon.Block010.half0193, GramData.Hexagon.Block010.half0193Geometry, HalfGeometryData.Hexagon.Block010.half0193, HalfGeometryData.Hexagon.Block010.half0193Plan⟩⟩, -- case0128
  ⟨64, 2, .bounds ⟨GramData.Hexagon.Block010.half0192, GramData.Hexagon.Block010.half0192Geometry, HalfGeometryData.Hexagon.Block010.half0192, HalfGeometryData.Hexagon.Block010.half0192Plan⟩ ⟨GramData.Hexagon.Block011.half0194, GramData.Hexagon.Block011.half0194Geometry, HalfGeometryData.Hexagon.Block011.half0194, HalfGeometryData.Hexagon.Block011.half0194Plan⟩⟩, -- case0129
  ⟨65, 1, .bounds ⟨GramData.Hexagon.Block011.half0195, GramData.Hexagon.Block011.half0195Geometry, HalfGeometryData.Hexagon.Block011.half0195, HalfGeometryData.Hexagon.Block011.half0195Plan⟩ ⟨GramData.Hexagon.Block011.half0196, GramData.Hexagon.Block011.half0196Geometry, HalfGeometryData.Hexagon.Block011.half0196, HalfGeometryData.Hexagon.Block011.half0196Plan⟩⟩, -- case0130
  ⟨65, 2, .bounds ⟨GramData.Hexagon.Block011.half0195, GramData.Hexagon.Block011.half0195Geometry, HalfGeometryData.Hexagon.Block011.half0195, HalfGeometryData.Hexagon.Block011.half0195Plan⟩ ⟨GramData.Hexagon.Block011.half0197, GramData.Hexagon.Block011.half0197Geometry, HalfGeometryData.Hexagon.Block011.half0197, HalfGeometryData.Hexagon.Block011.half0197Plan⟩⟩, -- case0131
  ⟨66, 1, .bounds ⟨GramData.Hexagon.Block011.half0198, GramData.Hexagon.Block011.half0198Geometry, HalfGeometryData.Hexagon.Block011.half0198, HalfGeometryData.Hexagon.Block011.half0198Plan⟩ ⟨GramData.Hexagon.Block011.half0199, GramData.Hexagon.Block011.half0199Geometry, HalfGeometryData.Hexagon.Block011.half0199, HalfGeometryData.Hexagon.Block011.half0199Plan⟩⟩, -- case0132
  ⟨66, 2, .bounds ⟨GramData.Hexagon.Block011.half0198, GramData.Hexagon.Block011.half0198Geometry, HalfGeometryData.Hexagon.Block011.half0198, HalfGeometryData.Hexagon.Block011.half0198Plan⟩ ⟨GramData.Hexagon.Block011.half0200, GramData.Hexagon.Block011.half0200Geometry, HalfGeometryData.Hexagon.Block011.half0200, HalfGeometryData.Hexagon.Block011.half0200Plan⟩⟩, -- case0133
  ⟨67, 1, .bounds ⟨GramData.Hexagon.Block011.half0201, GramData.Hexagon.Block011.half0201Geometry, HalfGeometryData.Hexagon.Block011.half0201, HalfGeometryData.Hexagon.Block011.half0201Plan⟩ ⟨GramData.Hexagon.Block011.half0202, GramData.Hexagon.Block011.half0202Geometry, HalfGeometryData.Hexagon.Block011.half0202, HalfGeometryData.Hexagon.Block011.half0202Plan⟩⟩, -- case0134
  ⟨67, 2, .bounds ⟨GramData.Hexagon.Block011.half0201, GramData.Hexagon.Block011.half0201Geometry, HalfGeometryData.Hexagon.Block011.half0201, HalfGeometryData.Hexagon.Block011.half0201Plan⟩ ⟨GramData.Hexagon.Block011.half0203, GramData.Hexagon.Block011.half0203Geometry, HalfGeometryData.Hexagon.Block011.half0203, HalfGeometryData.Hexagon.Block011.half0203Plan⟩⟩, -- case0135
  ⟨68, 1, .bounds ⟨GramData.Hexagon.Block011.half0204, GramData.Hexagon.Block011.half0204Geometry, HalfGeometryData.Hexagon.Block011.half0204, HalfGeometryData.Hexagon.Block011.half0204Plan⟩ ⟨GramData.Hexagon.Block011.half0205, GramData.Hexagon.Block011.half0205Geometry, HalfGeometryData.Hexagon.Block011.half0205, HalfGeometryData.Hexagon.Block011.half0205Plan⟩⟩, -- case0136
  ⟨68, 2, .bounds ⟨GramData.Hexagon.Block011.half0204, GramData.Hexagon.Block011.half0204Geometry, HalfGeometryData.Hexagon.Block011.half0204, HalfGeometryData.Hexagon.Block011.half0204Plan⟩ ⟨GramData.Hexagon.Block011.half0206, GramData.Hexagon.Block011.half0206Geometry, HalfGeometryData.Hexagon.Block011.half0206, HalfGeometryData.Hexagon.Block011.half0206Plan⟩⟩, -- case0137
  ⟨69, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0207⟩, -- case0138
  ⟨69, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0207⟩, -- case0139
  ⟨70, 1, .bounds ⟨GramData.Hexagon.Block011.half0210, GramData.Hexagon.Block011.half0210Geometry, HalfGeometryData.Hexagon.Block011.half0210, HalfGeometryData.Hexagon.Block011.half0210Plan⟩ ⟨GramData.Hexagon.Block011.half0211, GramData.Hexagon.Block011.half0211Geometry, HalfGeometryData.Hexagon.Block011.half0211, HalfGeometryData.Hexagon.Block011.half0211Plan⟩⟩, -- case0140
  ⟨70, 2, .bounds ⟨GramData.Hexagon.Block011.half0210, GramData.Hexagon.Block011.half0210Geometry, HalfGeometryData.Hexagon.Block011.half0210, HalfGeometryData.Hexagon.Block011.half0210Plan⟩ ⟨GramData.Hexagon.Block011.half0212, GramData.Hexagon.Block011.half0212Geometry, HalfGeometryData.Hexagon.Block011.half0212, HalfGeometryData.Hexagon.Block011.half0212Plan⟩⟩, -- case0141
  ⟨71, 1, .bounds ⟨GramData.Hexagon.Block012.half0213, GramData.Hexagon.Block012.half0213Geometry, HalfGeometryData.Hexagon.Block012.half0213, HalfGeometryData.Hexagon.Block012.half0213Plan⟩ ⟨GramData.Hexagon.Block012.half0214, GramData.Hexagon.Block012.half0214Geometry, HalfGeometryData.Hexagon.Block012.half0214, HalfGeometryData.Hexagon.Block012.half0214Plan⟩⟩, -- case0142
  ⟨71, 2, .bounds ⟨GramData.Hexagon.Block012.half0213, GramData.Hexagon.Block012.half0213Geometry, HalfGeometryData.Hexagon.Block012.half0213, HalfGeometryData.Hexagon.Block012.half0213Plan⟩ ⟨GramData.Hexagon.Block012.half0215, GramData.Hexagon.Block012.half0215Geometry, HalfGeometryData.Hexagon.Block012.half0215, HalfGeometryData.Hexagon.Block012.half0215Plan⟩⟩ -- case0143
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block010.half0192_check, GramData.Hexagon.Block010.half0192_role_check,
    HalfGeometryData.Hexagon.Block010.half0192_check, HalfGeometryData.Hexagon.Block010.half0192_plan_check,
    GramData.Hexagon.Block010.half0193_check, GramData.Hexagon.Block010.half0193_role_check,
    HalfGeometryData.Hexagon.Block010.half0193_check, HalfGeometryData.Hexagon.Block010.half0193_plan_check,
    GramData.Hexagon.Block011.half0194_check, GramData.Hexagon.Block011.half0194_role_check,
    HalfGeometryData.Hexagon.Block011.half0194_check, HalfGeometryData.Hexagon.Block011.half0194_plan_check,
    GramData.Hexagon.Block011.half0195_check, GramData.Hexagon.Block011.half0195_role_check,
    HalfGeometryData.Hexagon.Block011.half0195_check, HalfGeometryData.Hexagon.Block011.half0195_plan_check,
    GramData.Hexagon.Block011.half0196_check, GramData.Hexagon.Block011.half0196_role_check,
    HalfGeometryData.Hexagon.Block011.half0196_check, HalfGeometryData.Hexagon.Block011.half0196_plan_check,
    GramData.Hexagon.Block011.half0197_check, GramData.Hexagon.Block011.half0197_role_check,
    HalfGeometryData.Hexagon.Block011.half0197_check, HalfGeometryData.Hexagon.Block011.half0197_plan_check,
    GramData.Hexagon.Block011.half0198_check, GramData.Hexagon.Block011.half0198_role_check,
    HalfGeometryData.Hexagon.Block011.half0198_check, HalfGeometryData.Hexagon.Block011.half0198_plan_check,
    GramData.Hexagon.Block011.half0199_check, GramData.Hexagon.Block011.half0199_role_check,
    HalfGeometryData.Hexagon.Block011.half0199_check, HalfGeometryData.Hexagon.Block011.half0199_plan_check,
    GramData.Hexagon.Block011.half0200_check, GramData.Hexagon.Block011.half0200_role_check,
    HalfGeometryData.Hexagon.Block011.half0200_check, HalfGeometryData.Hexagon.Block011.half0200_plan_check,
    GramData.Hexagon.Block011.half0201_check, GramData.Hexagon.Block011.half0201_role_check,
    HalfGeometryData.Hexagon.Block011.half0201_check, HalfGeometryData.Hexagon.Block011.half0201_plan_check,
    GramData.Hexagon.Block011.half0202_check, GramData.Hexagon.Block011.half0202_role_check,
    HalfGeometryData.Hexagon.Block011.half0202_check, HalfGeometryData.Hexagon.Block011.half0202_plan_check,
    GramData.Hexagon.Block011.half0203_check, GramData.Hexagon.Block011.half0203_role_check,
    HalfGeometryData.Hexagon.Block011.half0203_check, HalfGeometryData.Hexagon.Block011.half0203_plan_check,
    GramData.Hexagon.Block011.half0204_check, GramData.Hexagon.Block011.half0204_role_check,
    HalfGeometryData.Hexagon.Block011.half0204_check, HalfGeometryData.Hexagon.Block011.half0204_plan_check,
    GramData.Hexagon.Block011.half0205_check, GramData.Hexagon.Block011.half0205_role_check,
    HalfGeometryData.Hexagon.Block011.half0205_check, HalfGeometryData.Hexagon.Block011.half0205_plan_check,
    GramData.Hexagon.Block011.half0206_check, GramData.Hexagon.Block011.half0206_role_check,
    HalfGeometryData.Hexagon.Block011.half0206_check, HalfGeometryData.Hexagon.Block011.half0206_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0207_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0207_role_check,
    GramData.Hexagon.Block011.half0210_check, GramData.Hexagon.Block011.half0210_role_check,
    HalfGeometryData.Hexagon.Block011.half0210_check, HalfGeometryData.Hexagon.Block011.half0210_plan_check,
    GramData.Hexagon.Block011.half0211_check, GramData.Hexagon.Block011.half0211_role_check,
    HalfGeometryData.Hexagon.Block011.half0211_check, HalfGeometryData.Hexagon.Block011.half0211_plan_check,
    GramData.Hexagon.Block011.half0212_check, GramData.Hexagon.Block011.half0212_role_check,
    HalfGeometryData.Hexagon.Block011.half0212_check, HalfGeometryData.Hexagon.Block011.half0212_plan_check,
    GramData.Hexagon.Block012.half0213_check, GramData.Hexagon.Block012.half0213_role_check,
    HalfGeometryData.Hexagon.Block012.half0213_check, HalfGeometryData.Hexagon.Block012.half0213_plan_check,
    GramData.Hexagon.Block012.half0214_check, GramData.Hexagon.Block012.half0214_role_check,
    HalfGeometryData.Hexagon.Block012.half0214_check, HalfGeometryData.Hexagon.Block012.half0214_plan_check,
    GramData.Hexagon.Block012.half0215_check, GramData.Hexagon.Block012.half0215_role_check,
    HalfGeometryData.Hexagon.Block012.half0215_check, HalfGeometryData.Hexagon.Block012.half0215_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block008
