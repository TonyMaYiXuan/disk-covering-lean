module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block022
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block023
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block016
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨128, 1, .bounds ⟨GramData.Hexagon.Block022.half0384, GramData.Hexagon.Block022.half0384Geometry, HalfGeometryData.Hexagon.Block022.half0384, HalfGeometryData.Hexagon.Block022.half0384Plan⟩ ⟨GramData.Hexagon.Block022.half0385, GramData.Hexagon.Block022.half0385Geometry, HalfGeometryData.Hexagon.Block022.half0385, HalfGeometryData.Hexagon.Block022.half0385Plan⟩⟩, -- case0256
  ⟨128, 2, .bounds ⟨GramData.Hexagon.Block022.half0384, GramData.Hexagon.Block022.half0384Geometry, HalfGeometryData.Hexagon.Block022.half0384, HalfGeometryData.Hexagon.Block022.half0384Plan⟩ ⟨GramData.Hexagon.Block022.half0386, GramData.Hexagon.Block022.half0386Geometry, HalfGeometryData.Hexagon.Block022.half0386, HalfGeometryData.Hexagon.Block022.half0386Plan⟩⟩, -- case0257
  ⟨129, 1, .bounds ⟨GramData.Hexagon.Block022.half0387, GramData.Hexagon.Block022.half0387Geometry, HalfGeometryData.Hexagon.Block022.half0387, HalfGeometryData.Hexagon.Block022.half0387Plan⟩ ⟨GramData.Hexagon.Block022.half0388, GramData.Hexagon.Block022.half0388Geometry, HalfGeometryData.Hexagon.Block022.half0388, HalfGeometryData.Hexagon.Block022.half0388Plan⟩⟩, -- case0258
  ⟨129, 2, .bounds ⟨GramData.Hexagon.Block022.half0387, GramData.Hexagon.Block022.half0387Geometry, HalfGeometryData.Hexagon.Block022.half0387, HalfGeometryData.Hexagon.Block022.half0387Plan⟩ ⟨GramData.Hexagon.Block022.half0389, GramData.Hexagon.Block022.half0389Geometry, HalfGeometryData.Hexagon.Block022.half0389, HalfGeometryData.Hexagon.Block022.half0389Plan⟩⟩, -- case0259
  ⟨130, 1, .bounds ⟨GramData.Hexagon.Block022.half0390, GramData.Hexagon.Block022.half0390Geometry, HalfGeometryData.Hexagon.Block022.half0390, HalfGeometryData.Hexagon.Block022.half0390Plan⟩ ⟨GramData.Hexagon.Block022.half0391, GramData.Hexagon.Block022.half0391Geometry, HalfGeometryData.Hexagon.Block022.half0391, HalfGeometryData.Hexagon.Block022.half0391Plan⟩⟩, -- case0260
  ⟨130, 2, .bounds ⟨GramData.Hexagon.Block022.half0390, GramData.Hexagon.Block022.half0390Geometry, HalfGeometryData.Hexagon.Block022.half0390, HalfGeometryData.Hexagon.Block022.half0390Plan⟩ ⟨GramData.Hexagon.Block023.half0392, GramData.Hexagon.Block023.half0392Geometry, HalfGeometryData.Hexagon.Block023.half0392, HalfGeometryData.Hexagon.Block023.half0392Plan⟩⟩, -- case0261
  ⟨131, 1, .bounds ⟨GramData.Hexagon.Block023.half0393, GramData.Hexagon.Block023.half0393Geometry, HalfGeometryData.Hexagon.Block023.half0393, HalfGeometryData.Hexagon.Block023.half0393Plan⟩ ⟨GramData.Hexagon.Block023.half0394, GramData.Hexagon.Block023.half0394Geometry, HalfGeometryData.Hexagon.Block023.half0394, HalfGeometryData.Hexagon.Block023.half0394Plan⟩⟩, -- case0262
  ⟨131, 2, .bounds ⟨GramData.Hexagon.Block023.half0393, GramData.Hexagon.Block023.half0393Geometry, HalfGeometryData.Hexagon.Block023.half0393, HalfGeometryData.Hexagon.Block023.half0393Plan⟩ ⟨GramData.Hexagon.Block023.half0395, GramData.Hexagon.Block023.half0395Geometry, HalfGeometryData.Hexagon.Block023.half0395, HalfGeometryData.Hexagon.Block023.half0395Plan⟩⟩, -- case0263
  ⟨132, 1, .bounds ⟨GramData.Hexagon.Block023.half0396, GramData.Hexagon.Block023.half0396Geometry, HalfGeometryData.Hexagon.Block023.half0396, HalfGeometryData.Hexagon.Block023.half0396Plan⟩ ⟨GramData.Hexagon.Block023.half0397, GramData.Hexagon.Block023.half0397Geometry, HalfGeometryData.Hexagon.Block023.half0397, HalfGeometryData.Hexagon.Block023.half0397Plan⟩⟩, -- case0264
  ⟨132, 2, .bounds ⟨GramData.Hexagon.Block023.half0396, GramData.Hexagon.Block023.half0396Geometry, HalfGeometryData.Hexagon.Block023.half0396, HalfGeometryData.Hexagon.Block023.half0396Plan⟩ ⟨GramData.Hexagon.Block023.half0398, GramData.Hexagon.Block023.half0398Geometry, HalfGeometryData.Hexagon.Block023.half0398, HalfGeometryData.Hexagon.Block023.half0398Plan⟩⟩, -- case0265
  ⟨133, 1, .bounds ⟨GramData.Hexagon.Block023.half0399, GramData.Hexagon.Block023.half0399Geometry, HalfGeometryData.Hexagon.Block023.half0399, HalfGeometryData.Hexagon.Block023.half0399Plan⟩ ⟨GramData.Hexagon.Block023.half0400, GramData.Hexagon.Block023.half0400Geometry, HalfGeometryData.Hexagon.Block023.half0400, HalfGeometryData.Hexagon.Block023.half0400Plan⟩⟩, -- case0266
  ⟨133, 2, .bounds ⟨GramData.Hexagon.Block023.half0399, GramData.Hexagon.Block023.half0399Geometry, HalfGeometryData.Hexagon.Block023.half0399, HalfGeometryData.Hexagon.Block023.half0399Plan⟩ ⟨GramData.Hexagon.Block023.half0401, GramData.Hexagon.Block023.half0401Geometry, HalfGeometryData.Hexagon.Block023.half0401, HalfGeometryData.Hexagon.Block023.half0401Plan⟩⟩, -- case0267
  ⟨134, 1, .bounds ⟨GramData.Hexagon.Block023.half0402, GramData.Hexagon.Block023.half0402Geometry, HalfGeometryData.Hexagon.Block023.half0402, HalfGeometryData.Hexagon.Block023.half0402Plan⟩ ⟨GramData.Hexagon.Block023.half0403, GramData.Hexagon.Block023.half0403Geometry, HalfGeometryData.Hexagon.Block023.half0403, HalfGeometryData.Hexagon.Block023.half0403Plan⟩⟩, -- case0268
  ⟨134, 2, .bounds ⟨GramData.Hexagon.Block023.half0402, GramData.Hexagon.Block023.half0402Geometry, HalfGeometryData.Hexagon.Block023.half0402, HalfGeometryData.Hexagon.Block023.half0402Plan⟩ ⟨GramData.Hexagon.Block023.half0404, GramData.Hexagon.Block023.half0404Geometry, HalfGeometryData.Hexagon.Block023.half0404, HalfGeometryData.Hexagon.Block023.half0404Plan⟩⟩, -- case0269
  ⟨135, 1, .bounds ⟨GramData.Hexagon.Block023.half0405, GramData.Hexagon.Block023.half0405Geometry, HalfGeometryData.Hexagon.Block023.half0405, HalfGeometryData.Hexagon.Block023.half0405Plan⟩ ⟨GramData.Hexagon.Block023.half0406, GramData.Hexagon.Block023.half0406Geometry, HalfGeometryData.Hexagon.Block023.half0406, HalfGeometryData.Hexagon.Block023.half0406Plan⟩⟩, -- case0270
  ⟨135, 2, .bounds ⟨GramData.Hexagon.Block023.half0405, GramData.Hexagon.Block023.half0405Geometry, HalfGeometryData.Hexagon.Block023.half0405, HalfGeometryData.Hexagon.Block023.half0405Plan⟩ ⟨GramData.Hexagon.Block023.half0407, GramData.Hexagon.Block023.half0407Geometry, HalfGeometryData.Hexagon.Block023.half0407, HalfGeometryData.Hexagon.Block023.half0407Plan⟩⟩ -- case0271
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block022.half0384_check, GramData.Hexagon.Block022.half0384_role_check,
    HalfGeometryData.Hexagon.Block022.half0384_check, HalfGeometryData.Hexagon.Block022.half0384_plan_check,
    GramData.Hexagon.Block022.half0385_check, GramData.Hexagon.Block022.half0385_role_check,
    HalfGeometryData.Hexagon.Block022.half0385_check, HalfGeometryData.Hexagon.Block022.half0385_plan_check,
    GramData.Hexagon.Block022.half0386_check, GramData.Hexagon.Block022.half0386_role_check,
    HalfGeometryData.Hexagon.Block022.half0386_check, HalfGeometryData.Hexagon.Block022.half0386_plan_check,
    GramData.Hexagon.Block022.half0387_check, GramData.Hexagon.Block022.half0387_role_check,
    HalfGeometryData.Hexagon.Block022.half0387_check, HalfGeometryData.Hexagon.Block022.half0387_plan_check,
    GramData.Hexagon.Block022.half0388_check, GramData.Hexagon.Block022.half0388_role_check,
    HalfGeometryData.Hexagon.Block022.half0388_check, HalfGeometryData.Hexagon.Block022.half0388_plan_check,
    GramData.Hexagon.Block022.half0389_check, GramData.Hexagon.Block022.half0389_role_check,
    HalfGeometryData.Hexagon.Block022.half0389_check, HalfGeometryData.Hexagon.Block022.half0389_plan_check,
    GramData.Hexagon.Block022.half0390_check, GramData.Hexagon.Block022.half0390_role_check,
    HalfGeometryData.Hexagon.Block022.half0390_check, HalfGeometryData.Hexagon.Block022.half0390_plan_check,
    GramData.Hexagon.Block022.half0391_check, GramData.Hexagon.Block022.half0391_role_check,
    HalfGeometryData.Hexagon.Block022.half0391_check, HalfGeometryData.Hexagon.Block022.half0391_plan_check,
    GramData.Hexagon.Block023.half0392_check, GramData.Hexagon.Block023.half0392_role_check,
    HalfGeometryData.Hexagon.Block023.half0392_check, HalfGeometryData.Hexagon.Block023.half0392_plan_check,
    GramData.Hexagon.Block023.half0393_check, GramData.Hexagon.Block023.half0393_role_check,
    HalfGeometryData.Hexagon.Block023.half0393_check, HalfGeometryData.Hexagon.Block023.half0393_plan_check,
    GramData.Hexagon.Block023.half0394_check, GramData.Hexagon.Block023.half0394_role_check,
    HalfGeometryData.Hexagon.Block023.half0394_check, HalfGeometryData.Hexagon.Block023.half0394_plan_check,
    GramData.Hexagon.Block023.half0395_check, GramData.Hexagon.Block023.half0395_role_check,
    HalfGeometryData.Hexagon.Block023.half0395_check, HalfGeometryData.Hexagon.Block023.half0395_plan_check,
    GramData.Hexagon.Block023.half0396_check, GramData.Hexagon.Block023.half0396_role_check,
    HalfGeometryData.Hexagon.Block023.half0396_check, HalfGeometryData.Hexagon.Block023.half0396_plan_check,
    GramData.Hexagon.Block023.half0397_check, GramData.Hexagon.Block023.half0397_role_check,
    HalfGeometryData.Hexagon.Block023.half0397_check, HalfGeometryData.Hexagon.Block023.half0397_plan_check,
    GramData.Hexagon.Block023.half0398_check, GramData.Hexagon.Block023.half0398_role_check,
    HalfGeometryData.Hexagon.Block023.half0398_check, HalfGeometryData.Hexagon.Block023.half0398_plan_check,
    GramData.Hexagon.Block023.half0399_check, GramData.Hexagon.Block023.half0399_role_check,
    HalfGeometryData.Hexagon.Block023.half0399_check, HalfGeometryData.Hexagon.Block023.half0399_plan_check,
    GramData.Hexagon.Block023.half0400_check, GramData.Hexagon.Block023.half0400_role_check,
    HalfGeometryData.Hexagon.Block023.half0400_check, HalfGeometryData.Hexagon.Block023.half0400_plan_check,
    GramData.Hexagon.Block023.half0401_check, GramData.Hexagon.Block023.half0401_role_check,
    HalfGeometryData.Hexagon.Block023.half0401_check, HalfGeometryData.Hexagon.Block023.half0401_plan_check,
    GramData.Hexagon.Block023.half0402_check, GramData.Hexagon.Block023.half0402_role_check,
    HalfGeometryData.Hexagon.Block023.half0402_check, HalfGeometryData.Hexagon.Block023.half0402_plan_check,
    GramData.Hexagon.Block023.half0403_check, GramData.Hexagon.Block023.half0403_role_check,
    HalfGeometryData.Hexagon.Block023.half0403_check, HalfGeometryData.Hexagon.Block023.half0403_plan_check,
    GramData.Hexagon.Block023.half0404_check, GramData.Hexagon.Block023.half0404_role_check,
    HalfGeometryData.Hexagon.Block023.half0404_check, HalfGeometryData.Hexagon.Block023.half0404_plan_check,
    GramData.Hexagon.Block023.half0405_check, GramData.Hexagon.Block023.half0405_role_check,
    HalfGeometryData.Hexagon.Block023.half0405_check, HalfGeometryData.Hexagon.Block023.half0405_plan_check,
    GramData.Hexagon.Block023.half0406_check, GramData.Hexagon.Block023.half0406_role_check,
    HalfGeometryData.Hexagon.Block023.half0406_check, HalfGeometryData.Hexagon.Block023.half0406_plan_check,
    GramData.Hexagon.Block023.half0407_check, GramData.Hexagon.Block023.half0407_role_check,
    HalfGeometryData.Hexagon.Block023.half0407_check, HalfGeometryData.Hexagon.Block023.half0407_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block016
