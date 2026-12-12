module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block001
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block002
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block001
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨8, 1, .bounds ⟨GramData.Hexagon.Block001.half0024, GramData.Hexagon.Block001.half0024Geometry, HalfGeometryData.Hexagon.Block001.half0024, HalfGeometryData.Hexagon.Block001.half0024Plan⟩ ⟨GramData.Hexagon.Block001.half0025, GramData.Hexagon.Block001.half0025Geometry, HalfGeometryData.Hexagon.Block001.half0025, HalfGeometryData.Hexagon.Block001.half0025Plan⟩⟩, -- case0016
  ⟨8, 2, .bounds ⟨GramData.Hexagon.Block001.half0024, GramData.Hexagon.Block001.half0024Geometry, HalfGeometryData.Hexagon.Block001.half0024, HalfGeometryData.Hexagon.Block001.half0024Plan⟩ ⟨GramData.Hexagon.Block001.half0026, GramData.Hexagon.Block001.half0026Geometry, HalfGeometryData.Hexagon.Block001.half0026, HalfGeometryData.Hexagon.Block001.half0026Plan⟩⟩, -- case0017
  ⟨9, 1, .bounds ⟨GramData.Hexagon.Block001.half0027, GramData.Hexagon.Block001.half0027Geometry, HalfGeometryData.Hexagon.Block001.half0027, HalfGeometryData.Hexagon.Block001.half0027Plan⟩ ⟨GramData.Hexagon.Block001.half0028, GramData.Hexagon.Block001.half0028Geometry, HalfGeometryData.Hexagon.Block001.half0028, HalfGeometryData.Hexagon.Block001.half0028Plan⟩⟩, -- case0018
  ⟨9, 2, .bounds ⟨GramData.Hexagon.Block001.half0027, GramData.Hexagon.Block001.half0027Geometry, HalfGeometryData.Hexagon.Block001.half0027, HalfGeometryData.Hexagon.Block001.half0027Plan⟩ ⟨GramData.Hexagon.Block001.half0029, GramData.Hexagon.Block001.half0029Geometry, HalfGeometryData.Hexagon.Block001.half0029, HalfGeometryData.Hexagon.Block001.half0029Plan⟩⟩, -- case0019
  ⟨10, 1, .bounds ⟨GramData.Hexagon.Block001.half0030, GramData.Hexagon.Block001.half0030Geometry, HalfGeometryData.Hexagon.Block001.half0030, HalfGeometryData.Hexagon.Block001.half0030Plan⟩ ⟨GramData.Hexagon.Block001.half0031, GramData.Hexagon.Block001.half0031Geometry, HalfGeometryData.Hexagon.Block001.half0031, HalfGeometryData.Hexagon.Block001.half0031Plan⟩⟩, -- case0020
  ⟨10, 2, .bounds ⟨GramData.Hexagon.Block001.half0030, GramData.Hexagon.Block001.half0030Geometry, HalfGeometryData.Hexagon.Block001.half0030, HalfGeometryData.Hexagon.Block001.half0030Plan⟩ ⟨GramData.Hexagon.Block001.half0032, GramData.Hexagon.Block001.half0032Geometry, HalfGeometryData.Hexagon.Block001.half0032, HalfGeometryData.Hexagon.Block001.half0032Plan⟩⟩, -- case0021
  ⟨11, 1, .bounds ⟨GramData.Hexagon.Block001.half0033, GramData.Hexagon.Block001.half0033Geometry, HalfGeometryData.Hexagon.Block001.half0033, HalfGeometryData.Hexagon.Block001.half0033Plan⟩ ⟨GramData.Hexagon.Block001.half0034, GramData.Hexagon.Block001.half0034Geometry, HalfGeometryData.Hexagon.Block001.half0034, HalfGeometryData.Hexagon.Block001.half0034Plan⟩⟩, -- case0022
  ⟨11, 2, .bounds ⟨GramData.Hexagon.Block001.half0033, GramData.Hexagon.Block001.half0033Geometry, HalfGeometryData.Hexagon.Block001.half0033, HalfGeometryData.Hexagon.Block001.half0033Plan⟩ ⟨GramData.Hexagon.Block001.half0035, GramData.Hexagon.Block001.half0035Geometry, HalfGeometryData.Hexagon.Block001.half0035, HalfGeometryData.Hexagon.Block001.half0035Plan⟩⟩, -- case0023
  ⟨12, 1, .bounds ⟨GramData.Hexagon.Block001.half0036, GramData.Hexagon.Block001.half0036Geometry, HalfGeometryData.Hexagon.Block001.half0036, HalfGeometryData.Hexagon.Block001.half0036Plan⟩ ⟨GramData.Hexagon.Block001.half0037, GramData.Hexagon.Block001.half0037Geometry, HalfGeometryData.Hexagon.Block001.half0037, HalfGeometryData.Hexagon.Block001.half0037Plan⟩⟩, -- case0024
  ⟨12, 2, .bounds ⟨GramData.Hexagon.Block001.half0036, GramData.Hexagon.Block001.half0036Geometry, HalfGeometryData.Hexagon.Block001.half0036, HalfGeometryData.Hexagon.Block001.half0036Plan⟩ ⟨GramData.Hexagon.Block002.half0038, GramData.Hexagon.Block002.half0038Geometry, HalfGeometryData.Hexagon.Block002.half0038, HalfGeometryData.Hexagon.Block002.half0038Plan⟩⟩, -- case0025
  ⟨13, 1, .bounds ⟨GramData.Hexagon.Block002.half0039, GramData.Hexagon.Block002.half0039Geometry, HalfGeometryData.Hexagon.Block002.half0039, HalfGeometryData.Hexagon.Block002.half0039Plan⟩ ⟨GramData.Hexagon.Block002.half0040, GramData.Hexagon.Block002.half0040Geometry, HalfGeometryData.Hexagon.Block002.half0040, HalfGeometryData.Hexagon.Block002.half0040Plan⟩⟩, -- case0026
  ⟨13, 2, .bounds ⟨GramData.Hexagon.Block002.half0039, GramData.Hexagon.Block002.half0039Geometry, HalfGeometryData.Hexagon.Block002.half0039, HalfGeometryData.Hexagon.Block002.half0039Plan⟩ ⟨GramData.Hexagon.Block002.half0041, GramData.Hexagon.Block002.half0041Geometry, HalfGeometryData.Hexagon.Block002.half0041, HalfGeometryData.Hexagon.Block002.half0041Plan⟩⟩, -- case0027
  ⟨14, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0042⟩, -- case0028
  ⟨14, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0042⟩, -- case0029
  ⟨15, 1, .bounds ⟨GramData.Hexagon.Block002.half0045, GramData.Hexagon.Block002.half0045Geometry, HalfGeometryData.Hexagon.Block002.half0045, HalfGeometryData.Hexagon.Block002.half0045Plan⟩ ⟨GramData.Hexagon.Block002.half0046, GramData.Hexagon.Block002.half0046Geometry, HalfGeometryData.Hexagon.Block002.half0046, HalfGeometryData.Hexagon.Block002.half0046Plan⟩⟩, -- case0030
  ⟨15, 2, .bounds ⟨GramData.Hexagon.Block002.half0045, GramData.Hexagon.Block002.half0045Geometry, HalfGeometryData.Hexagon.Block002.half0045, HalfGeometryData.Hexagon.Block002.half0045Plan⟩ ⟨GramData.Hexagon.Block002.half0047, GramData.Hexagon.Block002.half0047Geometry, HalfGeometryData.Hexagon.Block002.half0047, HalfGeometryData.Hexagon.Block002.half0047Plan⟩⟩ -- case0031
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block001.half0024_check, GramData.Hexagon.Block001.half0024_role_check,
    HalfGeometryData.Hexagon.Block001.half0024_check, HalfGeometryData.Hexagon.Block001.half0024_plan_check,
    GramData.Hexagon.Block001.half0025_check, GramData.Hexagon.Block001.half0025_role_check,
    HalfGeometryData.Hexagon.Block001.half0025_check, HalfGeometryData.Hexagon.Block001.half0025_plan_check,
    GramData.Hexagon.Block001.half0026_check, GramData.Hexagon.Block001.half0026_role_check,
    HalfGeometryData.Hexagon.Block001.half0026_check, HalfGeometryData.Hexagon.Block001.half0026_plan_check,
    GramData.Hexagon.Block001.half0027_check, GramData.Hexagon.Block001.half0027_role_check,
    HalfGeometryData.Hexagon.Block001.half0027_check, HalfGeometryData.Hexagon.Block001.half0027_plan_check,
    GramData.Hexagon.Block001.half0028_check, GramData.Hexagon.Block001.half0028_role_check,
    HalfGeometryData.Hexagon.Block001.half0028_check, HalfGeometryData.Hexagon.Block001.half0028_plan_check,
    GramData.Hexagon.Block001.half0029_check, GramData.Hexagon.Block001.half0029_role_check,
    HalfGeometryData.Hexagon.Block001.half0029_check, HalfGeometryData.Hexagon.Block001.half0029_plan_check,
    GramData.Hexagon.Block001.half0030_check, GramData.Hexagon.Block001.half0030_role_check,
    HalfGeometryData.Hexagon.Block001.half0030_check, HalfGeometryData.Hexagon.Block001.half0030_plan_check,
    GramData.Hexagon.Block001.half0031_check, GramData.Hexagon.Block001.half0031_role_check,
    HalfGeometryData.Hexagon.Block001.half0031_check, HalfGeometryData.Hexagon.Block001.half0031_plan_check,
    GramData.Hexagon.Block001.half0032_check, GramData.Hexagon.Block001.half0032_role_check,
    HalfGeometryData.Hexagon.Block001.half0032_check, HalfGeometryData.Hexagon.Block001.half0032_plan_check,
    GramData.Hexagon.Block001.half0033_check, GramData.Hexagon.Block001.half0033_role_check,
    HalfGeometryData.Hexagon.Block001.half0033_check, HalfGeometryData.Hexagon.Block001.half0033_plan_check,
    GramData.Hexagon.Block001.half0034_check, GramData.Hexagon.Block001.half0034_role_check,
    HalfGeometryData.Hexagon.Block001.half0034_check, HalfGeometryData.Hexagon.Block001.half0034_plan_check,
    GramData.Hexagon.Block001.half0035_check, GramData.Hexagon.Block001.half0035_role_check,
    HalfGeometryData.Hexagon.Block001.half0035_check, HalfGeometryData.Hexagon.Block001.half0035_plan_check,
    GramData.Hexagon.Block001.half0036_check, GramData.Hexagon.Block001.half0036_role_check,
    HalfGeometryData.Hexagon.Block001.half0036_check, HalfGeometryData.Hexagon.Block001.half0036_plan_check,
    GramData.Hexagon.Block001.half0037_check, GramData.Hexagon.Block001.half0037_role_check,
    HalfGeometryData.Hexagon.Block001.half0037_check, HalfGeometryData.Hexagon.Block001.half0037_plan_check,
    GramData.Hexagon.Block002.half0038_check, GramData.Hexagon.Block002.half0038_role_check,
    HalfGeometryData.Hexagon.Block002.half0038_check, HalfGeometryData.Hexagon.Block002.half0038_plan_check,
    GramData.Hexagon.Block002.half0039_check, GramData.Hexagon.Block002.half0039_role_check,
    HalfGeometryData.Hexagon.Block002.half0039_check, HalfGeometryData.Hexagon.Block002.half0039_plan_check,
    GramData.Hexagon.Block002.half0040_check, GramData.Hexagon.Block002.half0040_role_check,
    HalfGeometryData.Hexagon.Block002.half0040_check, HalfGeometryData.Hexagon.Block002.half0040_plan_check,
    GramData.Hexagon.Block002.half0041_check, GramData.Hexagon.Block002.half0041_role_check,
    HalfGeometryData.Hexagon.Block002.half0041_check, HalfGeometryData.Hexagon.Block002.half0041_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0042_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0042_role_check,
    GramData.Hexagon.Block002.half0045_check, GramData.Hexagon.Block002.half0045_role_check,
    HalfGeometryData.Hexagon.Block002.half0045_check, HalfGeometryData.Hexagon.Block002.half0045_plan_check,
    GramData.Hexagon.Block002.half0046_check, GramData.Hexagon.Block002.half0046_role_check,
    HalfGeometryData.Hexagon.Block002.half0046_check, HalfGeometryData.Hexagon.Block002.half0046_plan_check,
    GramData.Hexagon.Block002.half0047_check, GramData.Hexagon.Block002.half0047_role_check,
    HalfGeometryData.Hexagon.Block002.half0047_check, HalfGeometryData.Hexagon.Block002.half0047_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block001
