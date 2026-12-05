module

public import DiskCovering.N19.Lower.Hexagon.EmptyHalfData
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block001
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block002
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block001
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨8, 1, .bounds ⟨GramData.Block001.half0024, GramData.Block001.half0024Geometry, HalfGeometryData.Block001.half0024, HalfGeometryData.Block001.half0024Plan⟩ ⟨GramData.Block001.half0025, GramData.Block001.half0025Geometry, HalfGeometryData.Block001.half0025, HalfGeometryData.Block001.half0025Plan⟩⟩, -- case0016
  ⟨8, 2, .bounds ⟨GramData.Block001.half0024, GramData.Block001.half0024Geometry, HalfGeometryData.Block001.half0024, HalfGeometryData.Block001.half0024Plan⟩ ⟨GramData.Block001.half0026, GramData.Block001.half0026Geometry, HalfGeometryData.Block001.half0026, HalfGeometryData.Block001.half0026Plan⟩⟩, -- case0017
  ⟨9, 1, .bounds ⟨GramData.Block001.half0027, GramData.Block001.half0027Geometry, HalfGeometryData.Block001.half0027, HalfGeometryData.Block001.half0027Plan⟩ ⟨GramData.Block001.half0028, GramData.Block001.half0028Geometry, HalfGeometryData.Block001.half0028, HalfGeometryData.Block001.half0028Plan⟩⟩, -- case0018
  ⟨9, 2, .bounds ⟨GramData.Block001.half0027, GramData.Block001.half0027Geometry, HalfGeometryData.Block001.half0027, HalfGeometryData.Block001.half0027Plan⟩ ⟨GramData.Block001.half0029, GramData.Block001.half0029Geometry, HalfGeometryData.Block001.half0029, HalfGeometryData.Block001.half0029Plan⟩⟩, -- case0019
  ⟨10, 1, .bounds ⟨GramData.Block001.half0030, GramData.Block001.half0030Geometry, HalfGeometryData.Block001.half0030, HalfGeometryData.Block001.half0030Plan⟩ ⟨GramData.Block001.half0031, GramData.Block001.half0031Geometry, HalfGeometryData.Block001.half0031, HalfGeometryData.Block001.half0031Plan⟩⟩, -- case0020
  ⟨10, 2, .bounds ⟨GramData.Block001.half0030, GramData.Block001.half0030Geometry, HalfGeometryData.Block001.half0030, HalfGeometryData.Block001.half0030Plan⟩ ⟨GramData.Block001.half0032, GramData.Block001.half0032Geometry, HalfGeometryData.Block001.half0032, HalfGeometryData.Block001.half0032Plan⟩⟩, -- case0021
  ⟨11, 1, .bounds ⟨GramData.Block001.half0033, GramData.Block001.half0033Geometry, HalfGeometryData.Block001.half0033, HalfGeometryData.Block001.half0033Plan⟩ ⟨GramData.Block001.half0034, GramData.Block001.half0034Geometry, HalfGeometryData.Block001.half0034, HalfGeometryData.Block001.half0034Plan⟩⟩, -- case0022
  ⟨11, 2, .bounds ⟨GramData.Block001.half0033, GramData.Block001.half0033Geometry, HalfGeometryData.Block001.half0033, HalfGeometryData.Block001.half0033Plan⟩ ⟨GramData.Block001.half0035, GramData.Block001.half0035Geometry, HalfGeometryData.Block001.half0035, HalfGeometryData.Block001.half0035Plan⟩⟩, -- case0023
  ⟨12, 1, .bounds ⟨GramData.Block001.half0036, GramData.Block001.half0036Geometry, HalfGeometryData.Block001.half0036, HalfGeometryData.Block001.half0036Plan⟩ ⟨GramData.Block001.half0037, GramData.Block001.half0037Geometry, HalfGeometryData.Block001.half0037, HalfGeometryData.Block001.half0037Plan⟩⟩, -- case0024
  ⟨12, 2, .bounds ⟨GramData.Block001.half0036, GramData.Block001.half0036Geometry, HalfGeometryData.Block001.half0036, HalfGeometryData.Block001.half0036Plan⟩ ⟨GramData.Block002.half0038, GramData.Block002.half0038Geometry, HalfGeometryData.Block002.half0038, HalfGeometryData.Block002.half0038Plan⟩⟩, -- case0025
  ⟨13, 1, .bounds ⟨GramData.Block002.half0039, GramData.Block002.half0039Geometry, HalfGeometryData.Block002.half0039, HalfGeometryData.Block002.half0039Plan⟩ ⟨GramData.Block002.half0040, GramData.Block002.half0040Geometry, HalfGeometryData.Block002.half0040, HalfGeometryData.Block002.half0040Plan⟩⟩, -- case0026
  ⟨13, 2, .bounds ⟨GramData.Block002.half0039, GramData.Block002.half0039Geometry, HalfGeometryData.Block002.half0039, HalfGeometryData.Block002.half0039Plan⟩ ⟨GramData.Block002.half0041, GramData.Block002.half0041Geometry, HalfGeometryData.Block002.half0041, HalfGeometryData.Block002.half0041Plan⟩⟩, -- case0027
  ⟨14, 1, .empty EmptyHalfData.empty0042⟩, -- case0028
  ⟨14, 2, .empty EmptyHalfData.empty0042⟩, -- case0029
  ⟨15, 1, .bounds ⟨GramData.Block002.half0045, GramData.Block002.half0045Geometry, HalfGeometryData.Block002.half0045, HalfGeometryData.Block002.half0045Plan⟩ ⟨GramData.Block002.half0046, GramData.Block002.half0046Geometry, HalfGeometryData.Block002.half0046, HalfGeometryData.Block002.half0046Plan⟩⟩, -- case0030
  ⟨15, 2, .bounds ⟨GramData.Block002.half0045, GramData.Block002.half0045Geometry, HalfGeometryData.Block002.half0045, HalfGeometryData.Block002.half0045Plan⟩ ⟨GramData.Block002.half0047, GramData.Block002.half0047Geometry, HalfGeometryData.Block002.half0047, HalfGeometryData.Block002.half0047Plan⟩⟩ -- case0031
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block001.half0024_check, GramData.Block001.half0024_role_check,
    HalfGeometryData.Block001.half0024_check, HalfGeometryData.Block001.half0024_plan_check,
    GramData.Block001.half0025_check, GramData.Block001.half0025_role_check,
    HalfGeometryData.Block001.half0025_check, HalfGeometryData.Block001.half0025_plan_check,
    GramData.Block001.half0026_check, GramData.Block001.half0026_role_check,
    HalfGeometryData.Block001.half0026_check, HalfGeometryData.Block001.half0026_plan_check,
    GramData.Block001.half0027_check, GramData.Block001.half0027_role_check,
    HalfGeometryData.Block001.half0027_check, HalfGeometryData.Block001.half0027_plan_check,
    GramData.Block001.half0028_check, GramData.Block001.half0028_role_check,
    HalfGeometryData.Block001.half0028_check, HalfGeometryData.Block001.half0028_plan_check,
    GramData.Block001.half0029_check, GramData.Block001.half0029_role_check,
    HalfGeometryData.Block001.half0029_check, HalfGeometryData.Block001.half0029_plan_check,
    GramData.Block001.half0030_check, GramData.Block001.half0030_role_check,
    HalfGeometryData.Block001.half0030_check, HalfGeometryData.Block001.half0030_plan_check,
    GramData.Block001.half0031_check, GramData.Block001.half0031_role_check,
    HalfGeometryData.Block001.half0031_check, HalfGeometryData.Block001.half0031_plan_check,
    GramData.Block001.half0032_check, GramData.Block001.half0032_role_check,
    HalfGeometryData.Block001.half0032_check, HalfGeometryData.Block001.half0032_plan_check,
    GramData.Block001.half0033_check, GramData.Block001.half0033_role_check,
    HalfGeometryData.Block001.half0033_check, HalfGeometryData.Block001.half0033_plan_check,
    GramData.Block001.half0034_check, GramData.Block001.half0034_role_check,
    HalfGeometryData.Block001.half0034_check, HalfGeometryData.Block001.half0034_plan_check,
    GramData.Block001.half0035_check, GramData.Block001.half0035_role_check,
    HalfGeometryData.Block001.half0035_check, HalfGeometryData.Block001.half0035_plan_check,
    GramData.Block001.half0036_check, GramData.Block001.half0036_role_check,
    HalfGeometryData.Block001.half0036_check, HalfGeometryData.Block001.half0036_plan_check,
    GramData.Block001.half0037_check, GramData.Block001.half0037_role_check,
    HalfGeometryData.Block001.half0037_check, HalfGeometryData.Block001.half0037_plan_check,
    GramData.Block002.half0038_check, GramData.Block002.half0038_role_check,
    HalfGeometryData.Block002.half0038_check, HalfGeometryData.Block002.half0038_plan_check,
    GramData.Block002.half0039_check, GramData.Block002.half0039_role_check,
    HalfGeometryData.Block002.half0039_check, HalfGeometryData.Block002.half0039_plan_check,
    GramData.Block002.half0040_check, GramData.Block002.half0040_role_check,
    HalfGeometryData.Block002.half0040_check, HalfGeometryData.Block002.half0040_plan_check,
    GramData.Block002.half0041_check, GramData.Block002.half0041_role_check,
    HalfGeometryData.Block002.half0041_check, HalfGeometryData.Block002.half0041_plan_check,
    EmptyHalfData.empty0042_check, EmptyHalfData.empty0042_role_check,
    GramData.Block002.half0045_check, GramData.Block002.half0045_role_check,
    HalfGeometryData.Block002.half0045_check, HalfGeometryData.Block002.half0045_plan_check,
    GramData.Block002.half0046_check, GramData.Block002.half0046_role_check,
    HalfGeometryData.Block002.half0046_check, HalfGeometryData.Block002.half0046_plan_check,
    GramData.Block002.half0047_check, GramData.Block002.half0047_role_check,
    HalfGeometryData.Block002.half0047_check, HalfGeometryData.Block002.half0047_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block001
