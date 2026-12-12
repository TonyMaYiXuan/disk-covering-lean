module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block018
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block019
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block013
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨104, 1, .bounds ⟨GramData.Hexagon.Block018.half0312, GramData.Hexagon.Block018.half0312Geometry, HalfGeometryData.Hexagon.Block018.half0312, HalfGeometryData.Hexagon.Block018.half0312Plan⟩ ⟨GramData.Hexagon.Block018.half0313, GramData.Hexagon.Block018.half0313Geometry, HalfGeometryData.Hexagon.Block018.half0313, HalfGeometryData.Hexagon.Block018.half0313Plan⟩⟩, -- case0208
  ⟨104, 2, .bounds ⟨GramData.Hexagon.Block018.half0312, GramData.Hexagon.Block018.half0312Geometry, HalfGeometryData.Hexagon.Block018.half0312, HalfGeometryData.Hexagon.Block018.half0312Plan⟩ ⟨GramData.Hexagon.Block018.half0314, GramData.Hexagon.Block018.half0314Geometry, HalfGeometryData.Hexagon.Block018.half0314, HalfGeometryData.Hexagon.Block018.half0314Plan⟩⟩, -- case0209
  ⟨105, 1, .bounds ⟨GramData.Hexagon.Block018.half0315, GramData.Hexagon.Block018.half0315Geometry, HalfGeometryData.Hexagon.Block018.half0315, HalfGeometryData.Hexagon.Block018.half0315Plan⟩ ⟨GramData.Hexagon.Block018.half0316, GramData.Hexagon.Block018.half0316Geometry, HalfGeometryData.Hexagon.Block018.half0316, HalfGeometryData.Hexagon.Block018.half0316Plan⟩⟩, -- case0210
  ⟨105, 2, .bounds ⟨GramData.Hexagon.Block018.half0315, GramData.Hexagon.Block018.half0315Geometry, HalfGeometryData.Hexagon.Block018.half0315, HalfGeometryData.Hexagon.Block018.half0315Plan⟩ ⟨GramData.Hexagon.Block018.half0317, GramData.Hexagon.Block018.half0317Geometry, HalfGeometryData.Hexagon.Block018.half0317, HalfGeometryData.Hexagon.Block018.half0317Plan⟩⟩, -- case0211
  ⟨106, 1, .bounds ⟨GramData.Hexagon.Block018.half0318, GramData.Hexagon.Block018.half0318Geometry, HalfGeometryData.Hexagon.Block018.half0318, HalfGeometryData.Hexagon.Block018.half0318Plan⟩ ⟨GramData.Hexagon.Block018.half0319, GramData.Hexagon.Block018.half0319Geometry, HalfGeometryData.Hexagon.Block018.half0319, HalfGeometryData.Hexagon.Block018.half0319Plan⟩⟩, -- case0212
  ⟨106, 2, .bounds ⟨GramData.Hexagon.Block018.half0318, GramData.Hexagon.Block018.half0318Geometry, HalfGeometryData.Hexagon.Block018.half0318, HalfGeometryData.Hexagon.Block018.half0318Plan⟩ ⟨GramData.Hexagon.Block018.half0320, GramData.Hexagon.Block018.half0320Geometry, HalfGeometryData.Hexagon.Block018.half0320, HalfGeometryData.Hexagon.Block018.half0320Plan⟩⟩, -- case0213
  ⟨107, 1, .bounds ⟨GramData.Hexagon.Block018.half0321, GramData.Hexagon.Block018.half0321Geometry, HalfGeometryData.Hexagon.Block018.half0321, HalfGeometryData.Hexagon.Block018.half0321Plan⟩ ⟨GramData.Hexagon.Block018.half0322, GramData.Hexagon.Block018.half0322Geometry, HalfGeometryData.Hexagon.Block018.half0322, HalfGeometryData.Hexagon.Block018.half0322Plan⟩⟩, -- case0214
  ⟨107, 2, .bounds ⟨GramData.Hexagon.Block018.half0321, GramData.Hexagon.Block018.half0321Geometry, HalfGeometryData.Hexagon.Block018.half0321, HalfGeometryData.Hexagon.Block018.half0321Plan⟩ ⟨GramData.Hexagon.Block018.half0323, GramData.Hexagon.Block018.half0323Geometry, HalfGeometryData.Hexagon.Block018.half0323, HalfGeometryData.Hexagon.Block018.half0323Plan⟩⟩, -- case0215
  ⟨108, 1, .bounds ⟨GramData.Hexagon.Block018.half0324, GramData.Hexagon.Block018.half0324Geometry, HalfGeometryData.Hexagon.Block018.half0324, HalfGeometryData.Hexagon.Block018.half0324Plan⟩ ⟨GramData.Hexagon.Block018.half0325, GramData.Hexagon.Block018.half0325Geometry, HalfGeometryData.Hexagon.Block018.half0325, HalfGeometryData.Hexagon.Block018.half0325Plan⟩⟩, -- case0216
  ⟨108, 2, .bounds ⟨GramData.Hexagon.Block018.half0324, GramData.Hexagon.Block018.half0324Geometry, HalfGeometryData.Hexagon.Block018.half0324, HalfGeometryData.Hexagon.Block018.half0324Plan⟩ ⟨GramData.Hexagon.Block018.half0326, GramData.Hexagon.Block018.half0326Geometry, HalfGeometryData.Hexagon.Block018.half0326, HalfGeometryData.Hexagon.Block018.half0326Plan⟩⟩, -- case0217
  ⟨109, 1, .bounds ⟨GramData.Hexagon.Block018.half0327, GramData.Hexagon.Block018.half0327Geometry, HalfGeometryData.Hexagon.Block018.half0327, HalfGeometryData.Hexagon.Block018.half0327Plan⟩ ⟨GramData.Hexagon.Block019.half0328, GramData.Hexagon.Block019.half0328Geometry, HalfGeometryData.Hexagon.Block019.half0328, HalfGeometryData.Hexagon.Block019.half0328Plan⟩⟩, -- case0218
  ⟨109, 2, .bounds ⟨GramData.Hexagon.Block018.half0327, GramData.Hexagon.Block018.half0327Geometry, HalfGeometryData.Hexagon.Block018.half0327, HalfGeometryData.Hexagon.Block018.half0327Plan⟩ ⟨GramData.Hexagon.Block019.half0329, GramData.Hexagon.Block019.half0329Geometry, HalfGeometryData.Hexagon.Block019.half0329, HalfGeometryData.Hexagon.Block019.half0329Plan⟩⟩, -- case0219
  ⟨110, 1, .bounds ⟨GramData.Hexagon.Block019.half0330, GramData.Hexagon.Block019.half0330Geometry, HalfGeometryData.Hexagon.Block019.half0330, HalfGeometryData.Hexagon.Block019.half0330Plan⟩ ⟨GramData.Hexagon.Block019.half0331, GramData.Hexagon.Block019.half0331Geometry, HalfGeometryData.Hexagon.Block019.half0331, HalfGeometryData.Hexagon.Block019.half0331Plan⟩⟩, -- case0220
  ⟨110, 2, .bounds ⟨GramData.Hexagon.Block019.half0330, GramData.Hexagon.Block019.half0330Geometry, HalfGeometryData.Hexagon.Block019.half0330, HalfGeometryData.Hexagon.Block019.half0330Plan⟩ ⟨GramData.Hexagon.Block019.half0332, GramData.Hexagon.Block019.half0332Geometry, HalfGeometryData.Hexagon.Block019.half0332, HalfGeometryData.Hexagon.Block019.half0332Plan⟩⟩, -- case0221
  ⟨111, 1, .bounds ⟨GramData.Hexagon.Block019.half0333, GramData.Hexagon.Block019.half0333Geometry, HalfGeometryData.Hexagon.Block019.half0333, HalfGeometryData.Hexagon.Block019.half0333Plan⟩ ⟨GramData.Hexagon.Block019.half0334, GramData.Hexagon.Block019.half0334Geometry, HalfGeometryData.Hexagon.Block019.half0334, HalfGeometryData.Hexagon.Block019.half0334Plan⟩⟩, -- case0222
  ⟨111, 2, .bounds ⟨GramData.Hexagon.Block019.half0333, GramData.Hexagon.Block019.half0333Geometry, HalfGeometryData.Hexagon.Block019.half0333, HalfGeometryData.Hexagon.Block019.half0333Plan⟩ ⟨GramData.Hexagon.Block019.half0335, GramData.Hexagon.Block019.half0335Geometry, HalfGeometryData.Hexagon.Block019.half0335, HalfGeometryData.Hexagon.Block019.half0335Plan⟩⟩ -- case0223
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block018.half0312_check, GramData.Hexagon.Block018.half0312_role_check,
    HalfGeometryData.Hexagon.Block018.half0312_check, HalfGeometryData.Hexagon.Block018.half0312_plan_check,
    GramData.Hexagon.Block018.half0313_check, GramData.Hexagon.Block018.half0313_role_check,
    HalfGeometryData.Hexagon.Block018.half0313_check, HalfGeometryData.Hexagon.Block018.half0313_plan_check,
    GramData.Hexagon.Block018.half0314_check, GramData.Hexagon.Block018.half0314_role_check,
    HalfGeometryData.Hexagon.Block018.half0314_check, HalfGeometryData.Hexagon.Block018.half0314_plan_check,
    GramData.Hexagon.Block018.half0315_check, GramData.Hexagon.Block018.half0315_role_check,
    HalfGeometryData.Hexagon.Block018.half0315_check, HalfGeometryData.Hexagon.Block018.half0315_plan_check,
    GramData.Hexagon.Block018.half0316_check, GramData.Hexagon.Block018.half0316_role_check,
    HalfGeometryData.Hexagon.Block018.half0316_check, HalfGeometryData.Hexagon.Block018.half0316_plan_check,
    GramData.Hexagon.Block018.half0317_check, GramData.Hexagon.Block018.half0317_role_check,
    HalfGeometryData.Hexagon.Block018.half0317_check, HalfGeometryData.Hexagon.Block018.half0317_plan_check,
    GramData.Hexagon.Block018.half0318_check, GramData.Hexagon.Block018.half0318_role_check,
    HalfGeometryData.Hexagon.Block018.half0318_check, HalfGeometryData.Hexagon.Block018.half0318_plan_check,
    GramData.Hexagon.Block018.half0319_check, GramData.Hexagon.Block018.half0319_role_check,
    HalfGeometryData.Hexagon.Block018.half0319_check, HalfGeometryData.Hexagon.Block018.half0319_plan_check,
    GramData.Hexagon.Block018.half0320_check, GramData.Hexagon.Block018.half0320_role_check,
    HalfGeometryData.Hexagon.Block018.half0320_check, HalfGeometryData.Hexagon.Block018.half0320_plan_check,
    GramData.Hexagon.Block018.half0321_check, GramData.Hexagon.Block018.half0321_role_check,
    HalfGeometryData.Hexagon.Block018.half0321_check, HalfGeometryData.Hexagon.Block018.half0321_plan_check,
    GramData.Hexagon.Block018.half0322_check, GramData.Hexagon.Block018.half0322_role_check,
    HalfGeometryData.Hexagon.Block018.half0322_check, HalfGeometryData.Hexagon.Block018.half0322_plan_check,
    GramData.Hexagon.Block018.half0323_check, GramData.Hexagon.Block018.half0323_role_check,
    HalfGeometryData.Hexagon.Block018.half0323_check, HalfGeometryData.Hexagon.Block018.half0323_plan_check,
    GramData.Hexagon.Block018.half0324_check, GramData.Hexagon.Block018.half0324_role_check,
    HalfGeometryData.Hexagon.Block018.half0324_check, HalfGeometryData.Hexagon.Block018.half0324_plan_check,
    GramData.Hexagon.Block018.half0325_check, GramData.Hexagon.Block018.half0325_role_check,
    HalfGeometryData.Hexagon.Block018.half0325_check, HalfGeometryData.Hexagon.Block018.half0325_plan_check,
    GramData.Hexagon.Block018.half0326_check, GramData.Hexagon.Block018.half0326_role_check,
    HalfGeometryData.Hexagon.Block018.half0326_check, HalfGeometryData.Hexagon.Block018.half0326_plan_check,
    GramData.Hexagon.Block018.half0327_check, GramData.Hexagon.Block018.half0327_role_check,
    HalfGeometryData.Hexagon.Block018.half0327_check, HalfGeometryData.Hexagon.Block018.half0327_plan_check,
    GramData.Hexagon.Block019.half0328_check, GramData.Hexagon.Block019.half0328_role_check,
    HalfGeometryData.Hexagon.Block019.half0328_check, HalfGeometryData.Hexagon.Block019.half0328_plan_check,
    GramData.Hexagon.Block019.half0329_check, GramData.Hexagon.Block019.half0329_role_check,
    HalfGeometryData.Hexagon.Block019.half0329_check, HalfGeometryData.Hexagon.Block019.half0329_plan_check,
    GramData.Hexagon.Block019.half0330_check, GramData.Hexagon.Block019.half0330_role_check,
    HalfGeometryData.Hexagon.Block019.half0330_check, HalfGeometryData.Hexagon.Block019.half0330_plan_check,
    GramData.Hexagon.Block019.half0331_check, GramData.Hexagon.Block019.half0331_role_check,
    HalfGeometryData.Hexagon.Block019.half0331_check, HalfGeometryData.Hexagon.Block019.half0331_plan_check,
    GramData.Hexagon.Block019.half0332_check, GramData.Hexagon.Block019.half0332_role_check,
    HalfGeometryData.Hexagon.Block019.half0332_check, HalfGeometryData.Hexagon.Block019.half0332_plan_check,
    GramData.Hexagon.Block019.half0333_check, GramData.Hexagon.Block019.half0333_role_check,
    HalfGeometryData.Hexagon.Block019.half0333_check, HalfGeometryData.Hexagon.Block019.half0333_plan_check,
    GramData.Hexagon.Block019.half0334_check, GramData.Hexagon.Block019.half0334_role_check,
    HalfGeometryData.Hexagon.Block019.half0334_check, HalfGeometryData.Hexagon.Block019.half0334_plan_check,
    GramData.Hexagon.Block019.half0335_check, GramData.Hexagon.Block019.half0335_role_check,
    HalfGeometryData.Hexagon.Block019.half0335_check, HalfGeometryData.Hexagon.Block019.half0335_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block013
