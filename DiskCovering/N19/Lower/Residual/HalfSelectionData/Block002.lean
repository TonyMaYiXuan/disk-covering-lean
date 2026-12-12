module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block002
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block003
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block002
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨16, 1, .bounds ⟨GramData.Hexagon.Block002.half0048, GramData.Hexagon.Block002.half0048Geometry, HalfGeometryData.Hexagon.Block002.half0048, HalfGeometryData.Hexagon.Block002.half0048Plan⟩ ⟨GramData.Hexagon.Block002.half0049, GramData.Hexagon.Block002.half0049Geometry, HalfGeometryData.Hexagon.Block002.half0049, HalfGeometryData.Hexagon.Block002.half0049Plan⟩⟩, -- case0032
  ⟨16, 2, .bounds ⟨GramData.Hexagon.Block002.half0048, GramData.Hexagon.Block002.half0048Geometry, HalfGeometryData.Hexagon.Block002.half0048, HalfGeometryData.Hexagon.Block002.half0048Plan⟩ ⟨GramData.Hexagon.Block002.half0050, GramData.Hexagon.Block002.half0050Geometry, HalfGeometryData.Hexagon.Block002.half0050, HalfGeometryData.Hexagon.Block002.half0050Plan⟩⟩, -- case0033
  ⟨17, 1, .bounds ⟨GramData.Hexagon.Block002.half0051, GramData.Hexagon.Block002.half0051Geometry, HalfGeometryData.Hexagon.Block002.half0051, HalfGeometryData.Hexagon.Block002.half0051Plan⟩ ⟨GramData.Hexagon.Block002.half0052, GramData.Hexagon.Block002.half0052Geometry, HalfGeometryData.Hexagon.Block002.half0052, HalfGeometryData.Hexagon.Block002.half0052Plan⟩⟩, -- case0034
  ⟨17, 2, .bounds ⟨GramData.Hexagon.Block002.half0051, GramData.Hexagon.Block002.half0051Geometry, HalfGeometryData.Hexagon.Block002.half0051, HalfGeometryData.Hexagon.Block002.half0051Plan⟩ ⟨GramData.Hexagon.Block002.half0053, GramData.Hexagon.Block002.half0053Geometry, HalfGeometryData.Hexagon.Block002.half0053, HalfGeometryData.Hexagon.Block002.half0053Plan⟩⟩, -- case0035
  ⟨18, 1, .bounds ⟨GramData.Hexagon.Block002.half0054, GramData.Hexagon.Block002.half0054Geometry, HalfGeometryData.Hexagon.Block002.half0054, HalfGeometryData.Hexagon.Block002.half0054Plan⟩ ⟨GramData.Hexagon.Block002.half0055, GramData.Hexagon.Block002.half0055Geometry, HalfGeometryData.Hexagon.Block002.half0055, HalfGeometryData.Hexagon.Block002.half0055Plan⟩⟩, -- case0036
  ⟨18, 2, .bounds ⟨GramData.Hexagon.Block002.half0054, GramData.Hexagon.Block002.half0054Geometry, HalfGeometryData.Hexagon.Block002.half0054, HalfGeometryData.Hexagon.Block002.half0054Plan⟩ ⟨GramData.Hexagon.Block002.half0056, GramData.Hexagon.Block002.half0056Geometry, HalfGeometryData.Hexagon.Block002.half0056, HalfGeometryData.Hexagon.Block002.half0056Plan⟩⟩, -- case0037
  ⟨19, 1, .bounds ⟨GramData.Hexagon.Block003.half0057, GramData.Hexagon.Block003.half0057Geometry, HalfGeometryData.Hexagon.Block003.half0057, HalfGeometryData.Hexagon.Block003.half0057Plan⟩ ⟨GramData.Hexagon.Block003.half0058, GramData.Hexagon.Block003.half0058Geometry, HalfGeometryData.Hexagon.Block003.half0058, HalfGeometryData.Hexagon.Block003.half0058Plan⟩⟩, -- case0038
  ⟨19, 2, .bounds ⟨GramData.Hexagon.Block003.half0057, GramData.Hexagon.Block003.half0057Geometry, HalfGeometryData.Hexagon.Block003.half0057, HalfGeometryData.Hexagon.Block003.half0057Plan⟩ ⟨GramData.Hexagon.Block003.half0059, GramData.Hexagon.Block003.half0059Geometry, HalfGeometryData.Hexagon.Block003.half0059, HalfGeometryData.Hexagon.Block003.half0059Plan⟩⟩, -- case0039
  ⟨20, 1, .bounds ⟨GramData.Hexagon.Block003.half0060, GramData.Hexagon.Block003.half0060Geometry, HalfGeometryData.Hexagon.Block003.half0060, HalfGeometryData.Hexagon.Block003.half0060Plan⟩ ⟨GramData.Hexagon.Block003.half0061, GramData.Hexagon.Block003.half0061Geometry, HalfGeometryData.Hexagon.Block003.half0061, HalfGeometryData.Hexagon.Block003.half0061Plan⟩⟩, -- case0040
  ⟨20, 2, .bounds ⟨GramData.Hexagon.Block003.half0060, GramData.Hexagon.Block003.half0060Geometry, HalfGeometryData.Hexagon.Block003.half0060, HalfGeometryData.Hexagon.Block003.half0060Plan⟩ ⟨GramData.Hexagon.Block003.half0062, GramData.Hexagon.Block003.half0062Geometry, HalfGeometryData.Hexagon.Block003.half0062, HalfGeometryData.Hexagon.Block003.half0062Plan⟩⟩, -- case0041
  ⟨21, 1, .bounds ⟨GramData.Hexagon.Block003.half0063, GramData.Hexagon.Block003.half0063Geometry, HalfGeometryData.Hexagon.Block003.half0063, HalfGeometryData.Hexagon.Block003.half0063Plan⟩ ⟨GramData.Hexagon.Block003.half0064, GramData.Hexagon.Block003.half0064Geometry, HalfGeometryData.Hexagon.Block003.half0064, HalfGeometryData.Hexagon.Block003.half0064Plan⟩⟩, -- case0042
  ⟨21, 2, .bounds ⟨GramData.Hexagon.Block003.half0063, GramData.Hexagon.Block003.half0063Geometry, HalfGeometryData.Hexagon.Block003.half0063, HalfGeometryData.Hexagon.Block003.half0063Plan⟩ ⟨GramData.Hexagon.Block003.half0065, GramData.Hexagon.Block003.half0065Geometry, HalfGeometryData.Hexagon.Block003.half0065, HalfGeometryData.Hexagon.Block003.half0065Plan⟩⟩, -- case0043
  ⟨22, 1, .bounds ⟨GramData.Hexagon.Block003.half0066, GramData.Hexagon.Block003.half0066Geometry, HalfGeometryData.Hexagon.Block003.half0066, HalfGeometryData.Hexagon.Block003.half0066Plan⟩ ⟨GramData.Hexagon.Block003.half0067, GramData.Hexagon.Block003.half0067Geometry, HalfGeometryData.Hexagon.Block003.half0067, HalfGeometryData.Hexagon.Block003.half0067Plan⟩⟩, -- case0044
  ⟨22, 2, .bounds ⟨GramData.Hexagon.Block003.half0066, GramData.Hexagon.Block003.half0066Geometry, HalfGeometryData.Hexagon.Block003.half0066, HalfGeometryData.Hexagon.Block003.half0066Plan⟩ ⟨GramData.Hexagon.Block003.half0068, GramData.Hexagon.Block003.half0068Geometry, HalfGeometryData.Hexagon.Block003.half0068, HalfGeometryData.Hexagon.Block003.half0068Plan⟩⟩, -- case0045
  ⟨23, 1, .bounds ⟨GramData.Hexagon.Block003.half0069, GramData.Hexagon.Block003.half0069Geometry, HalfGeometryData.Hexagon.Block003.half0069, HalfGeometryData.Hexagon.Block003.half0069Plan⟩ ⟨GramData.Hexagon.Block003.half0070, GramData.Hexagon.Block003.half0070Geometry, HalfGeometryData.Hexagon.Block003.half0070, HalfGeometryData.Hexagon.Block003.half0070Plan⟩⟩, -- case0046
  ⟨23, 2, .bounds ⟨GramData.Hexagon.Block003.half0069, GramData.Hexagon.Block003.half0069Geometry, HalfGeometryData.Hexagon.Block003.half0069, HalfGeometryData.Hexagon.Block003.half0069Plan⟩ ⟨GramData.Hexagon.Block003.half0071, GramData.Hexagon.Block003.half0071Geometry, HalfGeometryData.Hexagon.Block003.half0071, HalfGeometryData.Hexagon.Block003.half0071Plan⟩⟩ -- case0047
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block002.half0048_check, GramData.Hexagon.Block002.half0048_role_check,
    HalfGeometryData.Hexagon.Block002.half0048_check, HalfGeometryData.Hexagon.Block002.half0048_plan_check,
    GramData.Hexagon.Block002.half0049_check, GramData.Hexagon.Block002.half0049_role_check,
    HalfGeometryData.Hexagon.Block002.half0049_check, HalfGeometryData.Hexagon.Block002.half0049_plan_check,
    GramData.Hexagon.Block002.half0050_check, GramData.Hexagon.Block002.half0050_role_check,
    HalfGeometryData.Hexagon.Block002.half0050_check, HalfGeometryData.Hexagon.Block002.half0050_plan_check,
    GramData.Hexagon.Block002.half0051_check, GramData.Hexagon.Block002.half0051_role_check,
    HalfGeometryData.Hexagon.Block002.half0051_check, HalfGeometryData.Hexagon.Block002.half0051_plan_check,
    GramData.Hexagon.Block002.half0052_check, GramData.Hexagon.Block002.half0052_role_check,
    HalfGeometryData.Hexagon.Block002.half0052_check, HalfGeometryData.Hexagon.Block002.half0052_plan_check,
    GramData.Hexagon.Block002.half0053_check, GramData.Hexagon.Block002.half0053_role_check,
    HalfGeometryData.Hexagon.Block002.half0053_check, HalfGeometryData.Hexagon.Block002.half0053_plan_check,
    GramData.Hexagon.Block002.half0054_check, GramData.Hexagon.Block002.half0054_role_check,
    HalfGeometryData.Hexagon.Block002.half0054_check, HalfGeometryData.Hexagon.Block002.half0054_plan_check,
    GramData.Hexagon.Block002.half0055_check, GramData.Hexagon.Block002.half0055_role_check,
    HalfGeometryData.Hexagon.Block002.half0055_check, HalfGeometryData.Hexagon.Block002.half0055_plan_check,
    GramData.Hexagon.Block002.half0056_check, GramData.Hexagon.Block002.half0056_role_check,
    HalfGeometryData.Hexagon.Block002.half0056_check, HalfGeometryData.Hexagon.Block002.half0056_plan_check,
    GramData.Hexagon.Block003.half0057_check, GramData.Hexagon.Block003.half0057_role_check,
    HalfGeometryData.Hexagon.Block003.half0057_check, HalfGeometryData.Hexagon.Block003.half0057_plan_check,
    GramData.Hexagon.Block003.half0058_check, GramData.Hexagon.Block003.half0058_role_check,
    HalfGeometryData.Hexagon.Block003.half0058_check, HalfGeometryData.Hexagon.Block003.half0058_plan_check,
    GramData.Hexagon.Block003.half0059_check, GramData.Hexagon.Block003.half0059_role_check,
    HalfGeometryData.Hexagon.Block003.half0059_check, HalfGeometryData.Hexagon.Block003.half0059_plan_check,
    GramData.Hexagon.Block003.half0060_check, GramData.Hexagon.Block003.half0060_role_check,
    HalfGeometryData.Hexagon.Block003.half0060_check, HalfGeometryData.Hexagon.Block003.half0060_plan_check,
    GramData.Hexagon.Block003.half0061_check, GramData.Hexagon.Block003.half0061_role_check,
    HalfGeometryData.Hexagon.Block003.half0061_check, HalfGeometryData.Hexagon.Block003.half0061_plan_check,
    GramData.Hexagon.Block003.half0062_check, GramData.Hexagon.Block003.half0062_role_check,
    HalfGeometryData.Hexagon.Block003.half0062_check, HalfGeometryData.Hexagon.Block003.half0062_plan_check,
    GramData.Hexagon.Block003.half0063_check, GramData.Hexagon.Block003.half0063_role_check,
    HalfGeometryData.Hexagon.Block003.half0063_check, HalfGeometryData.Hexagon.Block003.half0063_plan_check,
    GramData.Hexagon.Block003.half0064_check, GramData.Hexagon.Block003.half0064_role_check,
    HalfGeometryData.Hexagon.Block003.half0064_check, HalfGeometryData.Hexagon.Block003.half0064_plan_check,
    GramData.Hexagon.Block003.half0065_check, GramData.Hexagon.Block003.half0065_role_check,
    HalfGeometryData.Hexagon.Block003.half0065_check, HalfGeometryData.Hexagon.Block003.half0065_plan_check,
    GramData.Hexagon.Block003.half0066_check, GramData.Hexagon.Block003.half0066_role_check,
    HalfGeometryData.Hexagon.Block003.half0066_check, HalfGeometryData.Hexagon.Block003.half0066_plan_check,
    GramData.Hexagon.Block003.half0067_check, GramData.Hexagon.Block003.half0067_role_check,
    HalfGeometryData.Hexagon.Block003.half0067_check, HalfGeometryData.Hexagon.Block003.half0067_plan_check,
    GramData.Hexagon.Block003.half0068_check, GramData.Hexagon.Block003.half0068_role_check,
    HalfGeometryData.Hexagon.Block003.half0068_check, HalfGeometryData.Hexagon.Block003.half0068_plan_check,
    GramData.Hexagon.Block003.half0069_check, GramData.Hexagon.Block003.half0069_role_check,
    HalfGeometryData.Hexagon.Block003.half0069_check, HalfGeometryData.Hexagon.Block003.half0069_plan_check,
    GramData.Hexagon.Block003.half0070_check, GramData.Hexagon.Block003.half0070_role_check,
    HalfGeometryData.Hexagon.Block003.half0070_check, HalfGeometryData.Hexagon.Block003.half0070_plan_check,
    GramData.Hexagon.Block003.half0071_check, GramData.Hexagon.Block003.half0071_role_check,
    HalfGeometryData.Hexagon.Block003.half0071_check, HalfGeometryData.Hexagon.Block003.half0071_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block002
