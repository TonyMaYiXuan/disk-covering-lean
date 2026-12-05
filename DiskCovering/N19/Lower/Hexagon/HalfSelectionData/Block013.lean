module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block018
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block019
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block013
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨104, 1, .bounds ⟨GramData.Block018.half0312, GramData.Block018.half0312Geometry, HalfGeometryData.Block018.half0312, HalfGeometryData.Block018.half0312Plan⟩ ⟨GramData.Block018.half0313, GramData.Block018.half0313Geometry, HalfGeometryData.Block018.half0313, HalfGeometryData.Block018.half0313Plan⟩⟩, -- case0208
  ⟨104, 2, .bounds ⟨GramData.Block018.half0312, GramData.Block018.half0312Geometry, HalfGeometryData.Block018.half0312, HalfGeometryData.Block018.half0312Plan⟩ ⟨GramData.Block018.half0314, GramData.Block018.half0314Geometry, HalfGeometryData.Block018.half0314, HalfGeometryData.Block018.half0314Plan⟩⟩, -- case0209
  ⟨105, 1, .bounds ⟨GramData.Block018.half0315, GramData.Block018.half0315Geometry, HalfGeometryData.Block018.half0315, HalfGeometryData.Block018.half0315Plan⟩ ⟨GramData.Block018.half0316, GramData.Block018.half0316Geometry, HalfGeometryData.Block018.half0316, HalfGeometryData.Block018.half0316Plan⟩⟩, -- case0210
  ⟨105, 2, .bounds ⟨GramData.Block018.half0315, GramData.Block018.half0315Geometry, HalfGeometryData.Block018.half0315, HalfGeometryData.Block018.half0315Plan⟩ ⟨GramData.Block018.half0317, GramData.Block018.half0317Geometry, HalfGeometryData.Block018.half0317, HalfGeometryData.Block018.half0317Plan⟩⟩, -- case0211
  ⟨106, 1, .bounds ⟨GramData.Block018.half0318, GramData.Block018.half0318Geometry, HalfGeometryData.Block018.half0318, HalfGeometryData.Block018.half0318Plan⟩ ⟨GramData.Block018.half0319, GramData.Block018.half0319Geometry, HalfGeometryData.Block018.half0319, HalfGeometryData.Block018.half0319Plan⟩⟩, -- case0212
  ⟨106, 2, .bounds ⟨GramData.Block018.half0318, GramData.Block018.half0318Geometry, HalfGeometryData.Block018.half0318, HalfGeometryData.Block018.half0318Plan⟩ ⟨GramData.Block018.half0320, GramData.Block018.half0320Geometry, HalfGeometryData.Block018.half0320, HalfGeometryData.Block018.half0320Plan⟩⟩, -- case0213
  ⟨107, 1, .bounds ⟨GramData.Block018.half0321, GramData.Block018.half0321Geometry, HalfGeometryData.Block018.half0321, HalfGeometryData.Block018.half0321Plan⟩ ⟨GramData.Block018.half0322, GramData.Block018.half0322Geometry, HalfGeometryData.Block018.half0322, HalfGeometryData.Block018.half0322Plan⟩⟩, -- case0214
  ⟨107, 2, .bounds ⟨GramData.Block018.half0321, GramData.Block018.half0321Geometry, HalfGeometryData.Block018.half0321, HalfGeometryData.Block018.half0321Plan⟩ ⟨GramData.Block018.half0323, GramData.Block018.half0323Geometry, HalfGeometryData.Block018.half0323, HalfGeometryData.Block018.half0323Plan⟩⟩, -- case0215
  ⟨108, 1, .bounds ⟨GramData.Block018.half0324, GramData.Block018.half0324Geometry, HalfGeometryData.Block018.half0324, HalfGeometryData.Block018.half0324Plan⟩ ⟨GramData.Block018.half0325, GramData.Block018.half0325Geometry, HalfGeometryData.Block018.half0325, HalfGeometryData.Block018.half0325Plan⟩⟩, -- case0216
  ⟨108, 2, .bounds ⟨GramData.Block018.half0324, GramData.Block018.half0324Geometry, HalfGeometryData.Block018.half0324, HalfGeometryData.Block018.half0324Plan⟩ ⟨GramData.Block018.half0326, GramData.Block018.half0326Geometry, HalfGeometryData.Block018.half0326, HalfGeometryData.Block018.half0326Plan⟩⟩, -- case0217
  ⟨109, 1, .bounds ⟨GramData.Block018.half0327, GramData.Block018.half0327Geometry, HalfGeometryData.Block018.half0327, HalfGeometryData.Block018.half0327Plan⟩ ⟨GramData.Block019.half0328, GramData.Block019.half0328Geometry, HalfGeometryData.Block019.half0328, HalfGeometryData.Block019.half0328Plan⟩⟩, -- case0218
  ⟨109, 2, .bounds ⟨GramData.Block018.half0327, GramData.Block018.half0327Geometry, HalfGeometryData.Block018.half0327, HalfGeometryData.Block018.half0327Plan⟩ ⟨GramData.Block019.half0329, GramData.Block019.half0329Geometry, HalfGeometryData.Block019.half0329, HalfGeometryData.Block019.half0329Plan⟩⟩, -- case0219
  ⟨110, 1, .bounds ⟨GramData.Block019.half0330, GramData.Block019.half0330Geometry, HalfGeometryData.Block019.half0330, HalfGeometryData.Block019.half0330Plan⟩ ⟨GramData.Block019.half0331, GramData.Block019.half0331Geometry, HalfGeometryData.Block019.half0331, HalfGeometryData.Block019.half0331Plan⟩⟩, -- case0220
  ⟨110, 2, .bounds ⟨GramData.Block019.half0330, GramData.Block019.half0330Geometry, HalfGeometryData.Block019.half0330, HalfGeometryData.Block019.half0330Plan⟩ ⟨GramData.Block019.half0332, GramData.Block019.half0332Geometry, HalfGeometryData.Block019.half0332, HalfGeometryData.Block019.half0332Plan⟩⟩, -- case0221
  ⟨111, 1, .bounds ⟨GramData.Block019.half0333, GramData.Block019.half0333Geometry, HalfGeometryData.Block019.half0333, HalfGeometryData.Block019.half0333Plan⟩ ⟨GramData.Block019.half0334, GramData.Block019.half0334Geometry, HalfGeometryData.Block019.half0334, HalfGeometryData.Block019.half0334Plan⟩⟩, -- case0222
  ⟨111, 2, .bounds ⟨GramData.Block019.half0333, GramData.Block019.half0333Geometry, HalfGeometryData.Block019.half0333, HalfGeometryData.Block019.half0333Plan⟩ ⟨GramData.Block019.half0335, GramData.Block019.half0335Geometry, HalfGeometryData.Block019.half0335, HalfGeometryData.Block019.half0335Plan⟩⟩ -- case0223
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block018.half0312_check, GramData.Block018.half0312_role_check,
    HalfGeometryData.Block018.half0312_check, HalfGeometryData.Block018.half0312_plan_check,
    GramData.Block018.half0313_check, GramData.Block018.half0313_role_check,
    HalfGeometryData.Block018.half0313_check, HalfGeometryData.Block018.half0313_plan_check,
    GramData.Block018.half0314_check, GramData.Block018.half0314_role_check,
    HalfGeometryData.Block018.half0314_check, HalfGeometryData.Block018.half0314_plan_check,
    GramData.Block018.half0315_check, GramData.Block018.half0315_role_check,
    HalfGeometryData.Block018.half0315_check, HalfGeometryData.Block018.half0315_plan_check,
    GramData.Block018.half0316_check, GramData.Block018.half0316_role_check,
    HalfGeometryData.Block018.half0316_check, HalfGeometryData.Block018.half0316_plan_check,
    GramData.Block018.half0317_check, GramData.Block018.half0317_role_check,
    HalfGeometryData.Block018.half0317_check, HalfGeometryData.Block018.half0317_plan_check,
    GramData.Block018.half0318_check, GramData.Block018.half0318_role_check,
    HalfGeometryData.Block018.half0318_check, HalfGeometryData.Block018.half0318_plan_check,
    GramData.Block018.half0319_check, GramData.Block018.half0319_role_check,
    HalfGeometryData.Block018.half0319_check, HalfGeometryData.Block018.half0319_plan_check,
    GramData.Block018.half0320_check, GramData.Block018.half0320_role_check,
    HalfGeometryData.Block018.half0320_check, HalfGeometryData.Block018.half0320_plan_check,
    GramData.Block018.half0321_check, GramData.Block018.half0321_role_check,
    HalfGeometryData.Block018.half0321_check, HalfGeometryData.Block018.half0321_plan_check,
    GramData.Block018.half0322_check, GramData.Block018.half0322_role_check,
    HalfGeometryData.Block018.half0322_check, HalfGeometryData.Block018.half0322_plan_check,
    GramData.Block018.half0323_check, GramData.Block018.half0323_role_check,
    HalfGeometryData.Block018.half0323_check, HalfGeometryData.Block018.half0323_plan_check,
    GramData.Block018.half0324_check, GramData.Block018.half0324_role_check,
    HalfGeometryData.Block018.half0324_check, HalfGeometryData.Block018.half0324_plan_check,
    GramData.Block018.half0325_check, GramData.Block018.half0325_role_check,
    HalfGeometryData.Block018.half0325_check, HalfGeometryData.Block018.half0325_plan_check,
    GramData.Block018.half0326_check, GramData.Block018.half0326_role_check,
    HalfGeometryData.Block018.half0326_check, HalfGeometryData.Block018.half0326_plan_check,
    GramData.Block018.half0327_check, GramData.Block018.half0327_role_check,
    HalfGeometryData.Block018.half0327_check, HalfGeometryData.Block018.half0327_plan_check,
    GramData.Block019.half0328_check, GramData.Block019.half0328_role_check,
    HalfGeometryData.Block019.half0328_check, HalfGeometryData.Block019.half0328_plan_check,
    GramData.Block019.half0329_check, GramData.Block019.half0329_role_check,
    HalfGeometryData.Block019.half0329_check, HalfGeometryData.Block019.half0329_plan_check,
    GramData.Block019.half0330_check, GramData.Block019.half0330_role_check,
    HalfGeometryData.Block019.half0330_check, HalfGeometryData.Block019.half0330_plan_check,
    GramData.Block019.half0331_check, GramData.Block019.half0331_role_check,
    HalfGeometryData.Block019.half0331_check, HalfGeometryData.Block019.half0331_plan_check,
    GramData.Block019.half0332_check, GramData.Block019.half0332_role_check,
    HalfGeometryData.Block019.half0332_check, HalfGeometryData.Block019.half0332_plan_check,
    GramData.Block019.half0333_check, GramData.Block019.half0333_role_check,
    HalfGeometryData.Block019.half0333_check, HalfGeometryData.Block019.half0333_plan_check,
    GramData.Block019.half0334_check, GramData.Block019.half0334_role_check,
    HalfGeometryData.Block019.half0334_check, HalfGeometryData.Block019.half0334_plan_check,
    GramData.Block019.half0335_check, GramData.Block019.half0335_role_check,
    HalfGeometryData.Block019.half0335_check, HalfGeometryData.Block019.half0335_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block013
