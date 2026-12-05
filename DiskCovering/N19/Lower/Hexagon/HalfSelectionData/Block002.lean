module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block002
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block003
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block002
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨16, 1, .bounds ⟨GramData.Block002.half0048, GramData.Block002.half0048Geometry, HalfGeometryData.Block002.half0048, HalfGeometryData.Block002.half0048Plan⟩ ⟨GramData.Block002.half0049, GramData.Block002.half0049Geometry, HalfGeometryData.Block002.half0049, HalfGeometryData.Block002.half0049Plan⟩⟩, -- case0032
  ⟨16, 2, .bounds ⟨GramData.Block002.half0048, GramData.Block002.half0048Geometry, HalfGeometryData.Block002.half0048, HalfGeometryData.Block002.half0048Plan⟩ ⟨GramData.Block002.half0050, GramData.Block002.half0050Geometry, HalfGeometryData.Block002.half0050, HalfGeometryData.Block002.half0050Plan⟩⟩, -- case0033
  ⟨17, 1, .bounds ⟨GramData.Block002.half0051, GramData.Block002.half0051Geometry, HalfGeometryData.Block002.half0051, HalfGeometryData.Block002.half0051Plan⟩ ⟨GramData.Block002.half0052, GramData.Block002.half0052Geometry, HalfGeometryData.Block002.half0052, HalfGeometryData.Block002.half0052Plan⟩⟩, -- case0034
  ⟨17, 2, .bounds ⟨GramData.Block002.half0051, GramData.Block002.half0051Geometry, HalfGeometryData.Block002.half0051, HalfGeometryData.Block002.half0051Plan⟩ ⟨GramData.Block002.half0053, GramData.Block002.half0053Geometry, HalfGeometryData.Block002.half0053, HalfGeometryData.Block002.half0053Plan⟩⟩, -- case0035
  ⟨18, 1, .bounds ⟨GramData.Block002.half0054, GramData.Block002.half0054Geometry, HalfGeometryData.Block002.half0054, HalfGeometryData.Block002.half0054Plan⟩ ⟨GramData.Block002.half0055, GramData.Block002.half0055Geometry, HalfGeometryData.Block002.half0055, HalfGeometryData.Block002.half0055Plan⟩⟩, -- case0036
  ⟨18, 2, .bounds ⟨GramData.Block002.half0054, GramData.Block002.half0054Geometry, HalfGeometryData.Block002.half0054, HalfGeometryData.Block002.half0054Plan⟩ ⟨GramData.Block002.half0056, GramData.Block002.half0056Geometry, HalfGeometryData.Block002.half0056, HalfGeometryData.Block002.half0056Plan⟩⟩, -- case0037
  ⟨19, 1, .bounds ⟨GramData.Block003.half0057, GramData.Block003.half0057Geometry, HalfGeometryData.Block003.half0057, HalfGeometryData.Block003.half0057Plan⟩ ⟨GramData.Block003.half0058, GramData.Block003.half0058Geometry, HalfGeometryData.Block003.half0058, HalfGeometryData.Block003.half0058Plan⟩⟩, -- case0038
  ⟨19, 2, .bounds ⟨GramData.Block003.half0057, GramData.Block003.half0057Geometry, HalfGeometryData.Block003.half0057, HalfGeometryData.Block003.half0057Plan⟩ ⟨GramData.Block003.half0059, GramData.Block003.half0059Geometry, HalfGeometryData.Block003.half0059, HalfGeometryData.Block003.half0059Plan⟩⟩, -- case0039
  ⟨20, 1, .bounds ⟨GramData.Block003.half0060, GramData.Block003.half0060Geometry, HalfGeometryData.Block003.half0060, HalfGeometryData.Block003.half0060Plan⟩ ⟨GramData.Block003.half0061, GramData.Block003.half0061Geometry, HalfGeometryData.Block003.half0061, HalfGeometryData.Block003.half0061Plan⟩⟩, -- case0040
  ⟨20, 2, .bounds ⟨GramData.Block003.half0060, GramData.Block003.half0060Geometry, HalfGeometryData.Block003.half0060, HalfGeometryData.Block003.half0060Plan⟩ ⟨GramData.Block003.half0062, GramData.Block003.half0062Geometry, HalfGeometryData.Block003.half0062, HalfGeometryData.Block003.half0062Plan⟩⟩, -- case0041
  ⟨21, 1, .bounds ⟨GramData.Block003.half0063, GramData.Block003.half0063Geometry, HalfGeometryData.Block003.half0063, HalfGeometryData.Block003.half0063Plan⟩ ⟨GramData.Block003.half0064, GramData.Block003.half0064Geometry, HalfGeometryData.Block003.half0064, HalfGeometryData.Block003.half0064Plan⟩⟩, -- case0042
  ⟨21, 2, .bounds ⟨GramData.Block003.half0063, GramData.Block003.half0063Geometry, HalfGeometryData.Block003.half0063, HalfGeometryData.Block003.half0063Plan⟩ ⟨GramData.Block003.half0065, GramData.Block003.half0065Geometry, HalfGeometryData.Block003.half0065, HalfGeometryData.Block003.half0065Plan⟩⟩, -- case0043
  ⟨22, 1, .bounds ⟨GramData.Block003.half0066, GramData.Block003.half0066Geometry, HalfGeometryData.Block003.half0066, HalfGeometryData.Block003.half0066Plan⟩ ⟨GramData.Block003.half0067, GramData.Block003.half0067Geometry, HalfGeometryData.Block003.half0067, HalfGeometryData.Block003.half0067Plan⟩⟩, -- case0044
  ⟨22, 2, .bounds ⟨GramData.Block003.half0066, GramData.Block003.half0066Geometry, HalfGeometryData.Block003.half0066, HalfGeometryData.Block003.half0066Plan⟩ ⟨GramData.Block003.half0068, GramData.Block003.half0068Geometry, HalfGeometryData.Block003.half0068, HalfGeometryData.Block003.half0068Plan⟩⟩, -- case0045
  ⟨23, 1, .bounds ⟨GramData.Block003.half0069, GramData.Block003.half0069Geometry, HalfGeometryData.Block003.half0069, HalfGeometryData.Block003.half0069Plan⟩ ⟨GramData.Block003.half0070, GramData.Block003.half0070Geometry, HalfGeometryData.Block003.half0070, HalfGeometryData.Block003.half0070Plan⟩⟩, -- case0046
  ⟨23, 2, .bounds ⟨GramData.Block003.half0069, GramData.Block003.half0069Geometry, HalfGeometryData.Block003.half0069, HalfGeometryData.Block003.half0069Plan⟩ ⟨GramData.Block003.half0071, GramData.Block003.half0071Geometry, HalfGeometryData.Block003.half0071, HalfGeometryData.Block003.half0071Plan⟩⟩ -- case0047
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block002.half0048_check, GramData.Block002.half0048_role_check,
    HalfGeometryData.Block002.half0048_check, HalfGeometryData.Block002.half0048_plan_check,
    GramData.Block002.half0049_check, GramData.Block002.half0049_role_check,
    HalfGeometryData.Block002.half0049_check, HalfGeometryData.Block002.half0049_plan_check,
    GramData.Block002.half0050_check, GramData.Block002.half0050_role_check,
    HalfGeometryData.Block002.half0050_check, HalfGeometryData.Block002.half0050_plan_check,
    GramData.Block002.half0051_check, GramData.Block002.half0051_role_check,
    HalfGeometryData.Block002.half0051_check, HalfGeometryData.Block002.half0051_plan_check,
    GramData.Block002.half0052_check, GramData.Block002.half0052_role_check,
    HalfGeometryData.Block002.half0052_check, HalfGeometryData.Block002.half0052_plan_check,
    GramData.Block002.half0053_check, GramData.Block002.half0053_role_check,
    HalfGeometryData.Block002.half0053_check, HalfGeometryData.Block002.half0053_plan_check,
    GramData.Block002.half0054_check, GramData.Block002.half0054_role_check,
    HalfGeometryData.Block002.half0054_check, HalfGeometryData.Block002.half0054_plan_check,
    GramData.Block002.half0055_check, GramData.Block002.half0055_role_check,
    HalfGeometryData.Block002.half0055_check, HalfGeometryData.Block002.half0055_plan_check,
    GramData.Block002.half0056_check, GramData.Block002.half0056_role_check,
    HalfGeometryData.Block002.half0056_check, HalfGeometryData.Block002.half0056_plan_check,
    GramData.Block003.half0057_check, GramData.Block003.half0057_role_check,
    HalfGeometryData.Block003.half0057_check, HalfGeometryData.Block003.half0057_plan_check,
    GramData.Block003.half0058_check, GramData.Block003.half0058_role_check,
    HalfGeometryData.Block003.half0058_check, HalfGeometryData.Block003.half0058_plan_check,
    GramData.Block003.half0059_check, GramData.Block003.half0059_role_check,
    HalfGeometryData.Block003.half0059_check, HalfGeometryData.Block003.half0059_plan_check,
    GramData.Block003.half0060_check, GramData.Block003.half0060_role_check,
    HalfGeometryData.Block003.half0060_check, HalfGeometryData.Block003.half0060_plan_check,
    GramData.Block003.half0061_check, GramData.Block003.half0061_role_check,
    HalfGeometryData.Block003.half0061_check, HalfGeometryData.Block003.half0061_plan_check,
    GramData.Block003.half0062_check, GramData.Block003.half0062_role_check,
    HalfGeometryData.Block003.half0062_check, HalfGeometryData.Block003.half0062_plan_check,
    GramData.Block003.half0063_check, GramData.Block003.half0063_role_check,
    HalfGeometryData.Block003.half0063_check, HalfGeometryData.Block003.half0063_plan_check,
    GramData.Block003.half0064_check, GramData.Block003.half0064_role_check,
    HalfGeometryData.Block003.half0064_check, HalfGeometryData.Block003.half0064_plan_check,
    GramData.Block003.half0065_check, GramData.Block003.half0065_role_check,
    HalfGeometryData.Block003.half0065_check, HalfGeometryData.Block003.half0065_plan_check,
    GramData.Block003.half0066_check, GramData.Block003.half0066_role_check,
    HalfGeometryData.Block003.half0066_check, HalfGeometryData.Block003.half0066_plan_check,
    GramData.Block003.half0067_check, GramData.Block003.half0067_role_check,
    HalfGeometryData.Block003.half0067_check, HalfGeometryData.Block003.half0067_plan_check,
    GramData.Block003.half0068_check, GramData.Block003.half0068_role_check,
    HalfGeometryData.Block003.half0068_check, HalfGeometryData.Block003.half0068_plan_check,
    GramData.Block003.half0069_check, GramData.Block003.half0069_role_check,
    HalfGeometryData.Block003.half0069_check, HalfGeometryData.Block003.half0069_plan_check,
    GramData.Block003.half0070_check, GramData.Block003.half0070_role_check,
    HalfGeometryData.Block003.half0070_check, HalfGeometryData.Block003.half0070_plan_check,
    GramData.Block003.half0071_check, GramData.Block003.half0071_role_check,
    HalfGeometryData.Block003.half0071_check, HalfGeometryData.Block003.half0071_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block002
