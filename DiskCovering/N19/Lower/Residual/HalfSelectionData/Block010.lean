module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block013
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block014
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block015
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block010
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨80, 1, .bounds ⟨GramData.Hexagon.Block013.half0240, GramData.Hexagon.Block013.half0240Geometry, HalfGeometryData.Hexagon.Block013.half0240, HalfGeometryData.Hexagon.Block013.half0240Plan⟩ ⟨GramData.Hexagon.Block013.half0241, GramData.Hexagon.Block013.half0241Geometry, HalfGeometryData.Hexagon.Block013.half0241, HalfGeometryData.Hexagon.Block013.half0241Plan⟩⟩, -- case0160
  ⟨80, 2, .bounds ⟨GramData.Hexagon.Block013.half0240, GramData.Hexagon.Block013.half0240Geometry, HalfGeometryData.Hexagon.Block013.half0240, HalfGeometryData.Hexagon.Block013.half0240Plan⟩ ⟨GramData.Hexagon.Block013.half0242, GramData.Hexagon.Block013.half0242Geometry, HalfGeometryData.Hexagon.Block013.half0242, HalfGeometryData.Hexagon.Block013.half0242Plan⟩⟩, -- case0161
  ⟨81, 1, .bounds ⟨GramData.Hexagon.Block013.half0243, GramData.Hexagon.Block013.half0243Geometry, HalfGeometryData.Hexagon.Block013.half0243, HalfGeometryData.Hexagon.Block013.half0243Plan⟩ ⟨GramData.Hexagon.Block013.half0244, GramData.Hexagon.Block013.half0244Geometry, HalfGeometryData.Hexagon.Block013.half0244, HalfGeometryData.Hexagon.Block013.half0244Plan⟩⟩, -- case0162
  ⟨81, 2, .bounds ⟨GramData.Hexagon.Block013.half0243, GramData.Hexagon.Block013.half0243Geometry, HalfGeometryData.Hexagon.Block013.half0243, HalfGeometryData.Hexagon.Block013.half0243Plan⟩ ⟨GramData.Hexagon.Block014.half0245, GramData.Hexagon.Block014.half0245Geometry, HalfGeometryData.Hexagon.Block014.half0245, HalfGeometryData.Hexagon.Block014.half0245Plan⟩⟩, -- case0163
  ⟨82, 1, .bounds ⟨GramData.Hexagon.Block014.half0246, GramData.Hexagon.Block014.half0246Geometry, HalfGeometryData.Hexagon.Block014.half0246, HalfGeometryData.Hexagon.Block014.half0246Plan⟩ ⟨GramData.Hexagon.Block014.half0247, GramData.Hexagon.Block014.half0247Geometry, HalfGeometryData.Hexagon.Block014.half0247, HalfGeometryData.Hexagon.Block014.half0247Plan⟩⟩, -- case0164
  ⟨82, 2, .bounds ⟨GramData.Hexagon.Block014.half0246, GramData.Hexagon.Block014.half0246Geometry, HalfGeometryData.Hexagon.Block014.half0246, HalfGeometryData.Hexagon.Block014.half0246Plan⟩ ⟨GramData.Hexagon.Block014.half0248, GramData.Hexagon.Block014.half0248Geometry, HalfGeometryData.Hexagon.Block014.half0248, HalfGeometryData.Hexagon.Block014.half0248Plan⟩⟩, -- case0165
  ⟨83, 1, .bounds ⟨GramData.Hexagon.Block014.half0249, GramData.Hexagon.Block014.half0249Geometry, HalfGeometryData.Hexagon.Block014.half0249, HalfGeometryData.Hexagon.Block014.half0249Plan⟩ ⟨GramData.Hexagon.Block014.half0250, GramData.Hexagon.Block014.half0250Geometry, HalfGeometryData.Hexagon.Block014.half0250, HalfGeometryData.Hexagon.Block014.half0250Plan⟩⟩, -- case0166
  ⟨83, 2, .bounds ⟨GramData.Hexagon.Block014.half0249, GramData.Hexagon.Block014.half0249Geometry, HalfGeometryData.Hexagon.Block014.half0249, HalfGeometryData.Hexagon.Block014.half0249Plan⟩ ⟨GramData.Hexagon.Block014.half0251, GramData.Hexagon.Block014.half0251Geometry, HalfGeometryData.Hexagon.Block014.half0251, HalfGeometryData.Hexagon.Block014.half0251Plan⟩⟩, -- case0167
  ⟨84, 1, .bounds ⟨GramData.Hexagon.Block014.half0252, GramData.Hexagon.Block014.half0252Geometry, HalfGeometryData.Hexagon.Block014.half0252, HalfGeometryData.Hexagon.Block014.half0252Plan⟩ ⟨GramData.Hexagon.Block014.half0253, GramData.Hexagon.Block014.half0253Geometry, HalfGeometryData.Hexagon.Block014.half0253, HalfGeometryData.Hexagon.Block014.half0253Plan⟩⟩, -- case0168
  ⟨84, 2, .bounds ⟨GramData.Hexagon.Block014.half0252, GramData.Hexagon.Block014.half0252Geometry, HalfGeometryData.Hexagon.Block014.half0252, HalfGeometryData.Hexagon.Block014.half0252Plan⟩ ⟨GramData.Hexagon.Block014.half0254, GramData.Hexagon.Block014.half0254Geometry, HalfGeometryData.Hexagon.Block014.half0254, HalfGeometryData.Hexagon.Block014.half0254Plan⟩⟩, -- case0169
  ⟨85, 1, .bounds ⟨GramData.Hexagon.Block014.half0255, GramData.Hexagon.Block014.half0255Geometry, HalfGeometryData.Hexagon.Block014.half0255, HalfGeometryData.Hexagon.Block014.half0255Plan⟩ ⟨GramData.Hexagon.Block014.half0256, GramData.Hexagon.Block014.half0256Geometry, HalfGeometryData.Hexagon.Block014.half0256, HalfGeometryData.Hexagon.Block014.half0256Plan⟩⟩, -- case0170
  ⟨85, 2, .bounds ⟨GramData.Hexagon.Block014.half0255, GramData.Hexagon.Block014.half0255Geometry, HalfGeometryData.Hexagon.Block014.half0255, HalfGeometryData.Hexagon.Block014.half0255Plan⟩ ⟨GramData.Hexagon.Block014.half0257, GramData.Hexagon.Block014.half0257Geometry, HalfGeometryData.Hexagon.Block014.half0257, HalfGeometryData.Hexagon.Block014.half0257Plan⟩⟩, -- case0171
  ⟨86, 1, .bounds ⟨GramData.Hexagon.Block014.half0258, GramData.Hexagon.Block014.half0258Geometry, HalfGeometryData.Hexagon.Block014.half0258, HalfGeometryData.Hexagon.Block014.half0258Plan⟩ ⟨GramData.Hexagon.Block014.half0259, GramData.Hexagon.Block014.half0259Geometry, HalfGeometryData.Hexagon.Block014.half0259, HalfGeometryData.Hexagon.Block014.half0259Plan⟩⟩, -- case0172
  ⟨86, 2, .bounds ⟨GramData.Hexagon.Block014.half0258, GramData.Hexagon.Block014.half0258Geometry, HalfGeometryData.Hexagon.Block014.half0258, HalfGeometryData.Hexagon.Block014.half0258Plan⟩ ⟨GramData.Hexagon.Block014.half0260, GramData.Hexagon.Block014.half0260Geometry, HalfGeometryData.Hexagon.Block014.half0260, HalfGeometryData.Hexagon.Block014.half0260Plan⟩⟩, -- case0173
  ⟨87, 1, .bounds ⟨GramData.Hexagon.Block015.half0261, GramData.Hexagon.Block015.half0261Geometry, HalfGeometryData.Hexagon.Block015.half0261, HalfGeometryData.Hexagon.Block015.half0261Plan⟩ ⟨GramData.Hexagon.Block015.half0262, GramData.Hexagon.Block015.half0262Geometry, HalfGeometryData.Hexagon.Block015.half0262, HalfGeometryData.Hexagon.Block015.half0262Plan⟩⟩, -- case0174
  ⟨87, 2, .bounds ⟨GramData.Hexagon.Block015.half0261, GramData.Hexagon.Block015.half0261Geometry, HalfGeometryData.Hexagon.Block015.half0261, HalfGeometryData.Hexagon.Block015.half0261Plan⟩ ⟨GramData.Hexagon.Block015.half0263, GramData.Hexagon.Block015.half0263Geometry, HalfGeometryData.Hexagon.Block015.half0263, HalfGeometryData.Hexagon.Block015.half0263Plan⟩⟩ -- case0175
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block013.half0240_check, GramData.Hexagon.Block013.half0240_role_check,
    HalfGeometryData.Hexagon.Block013.half0240_check, HalfGeometryData.Hexagon.Block013.half0240_plan_check,
    GramData.Hexagon.Block013.half0241_check, GramData.Hexagon.Block013.half0241_role_check,
    HalfGeometryData.Hexagon.Block013.half0241_check, HalfGeometryData.Hexagon.Block013.half0241_plan_check,
    GramData.Hexagon.Block013.half0242_check, GramData.Hexagon.Block013.half0242_role_check,
    HalfGeometryData.Hexagon.Block013.half0242_check, HalfGeometryData.Hexagon.Block013.half0242_plan_check,
    GramData.Hexagon.Block013.half0243_check, GramData.Hexagon.Block013.half0243_role_check,
    HalfGeometryData.Hexagon.Block013.half0243_check, HalfGeometryData.Hexagon.Block013.half0243_plan_check,
    GramData.Hexagon.Block013.half0244_check, GramData.Hexagon.Block013.half0244_role_check,
    HalfGeometryData.Hexagon.Block013.half0244_check, HalfGeometryData.Hexagon.Block013.half0244_plan_check,
    GramData.Hexagon.Block014.half0245_check, GramData.Hexagon.Block014.half0245_role_check,
    HalfGeometryData.Hexagon.Block014.half0245_check, HalfGeometryData.Hexagon.Block014.half0245_plan_check,
    GramData.Hexagon.Block014.half0246_check, GramData.Hexagon.Block014.half0246_role_check,
    HalfGeometryData.Hexagon.Block014.half0246_check, HalfGeometryData.Hexagon.Block014.half0246_plan_check,
    GramData.Hexagon.Block014.half0247_check, GramData.Hexagon.Block014.half0247_role_check,
    HalfGeometryData.Hexagon.Block014.half0247_check, HalfGeometryData.Hexagon.Block014.half0247_plan_check,
    GramData.Hexagon.Block014.half0248_check, GramData.Hexagon.Block014.half0248_role_check,
    HalfGeometryData.Hexagon.Block014.half0248_check, HalfGeometryData.Hexagon.Block014.half0248_plan_check,
    GramData.Hexagon.Block014.half0249_check, GramData.Hexagon.Block014.half0249_role_check,
    HalfGeometryData.Hexagon.Block014.half0249_check, HalfGeometryData.Hexagon.Block014.half0249_plan_check,
    GramData.Hexagon.Block014.half0250_check, GramData.Hexagon.Block014.half0250_role_check,
    HalfGeometryData.Hexagon.Block014.half0250_check, HalfGeometryData.Hexagon.Block014.half0250_plan_check,
    GramData.Hexagon.Block014.half0251_check, GramData.Hexagon.Block014.half0251_role_check,
    HalfGeometryData.Hexagon.Block014.half0251_check, HalfGeometryData.Hexagon.Block014.half0251_plan_check,
    GramData.Hexagon.Block014.half0252_check, GramData.Hexagon.Block014.half0252_role_check,
    HalfGeometryData.Hexagon.Block014.half0252_check, HalfGeometryData.Hexagon.Block014.half0252_plan_check,
    GramData.Hexagon.Block014.half0253_check, GramData.Hexagon.Block014.half0253_role_check,
    HalfGeometryData.Hexagon.Block014.half0253_check, HalfGeometryData.Hexagon.Block014.half0253_plan_check,
    GramData.Hexagon.Block014.half0254_check, GramData.Hexagon.Block014.half0254_role_check,
    HalfGeometryData.Hexagon.Block014.half0254_check, HalfGeometryData.Hexagon.Block014.half0254_plan_check,
    GramData.Hexagon.Block014.half0255_check, GramData.Hexagon.Block014.half0255_role_check,
    HalfGeometryData.Hexagon.Block014.half0255_check, HalfGeometryData.Hexagon.Block014.half0255_plan_check,
    GramData.Hexagon.Block014.half0256_check, GramData.Hexagon.Block014.half0256_role_check,
    HalfGeometryData.Hexagon.Block014.half0256_check, HalfGeometryData.Hexagon.Block014.half0256_plan_check,
    GramData.Hexagon.Block014.half0257_check, GramData.Hexagon.Block014.half0257_role_check,
    HalfGeometryData.Hexagon.Block014.half0257_check, HalfGeometryData.Hexagon.Block014.half0257_plan_check,
    GramData.Hexagon.Block014.half0258_check, GramData.Hexagon.Block014.half0258_role_check,
    HalfGeometryData.Hexagon.Block014.half0258_check, HalfGeometryData.Hexagon.Block014.half0258_plan_check,
    GramData.Hexagon.Block014.half0259_check, GramData.Hexagon.Block014.half0259_role_check,
    HalfGeometryData.Hexagon.Block014.half0259_check, HalfGeometryData.Hexagon.Block014.half0259_plan_check,
    GramData.Hexagon.Block014.half0260_check, GramData.Hexagon.Block014.half0260_role_check,
    HalfGeometryData.Hexagon.Block014.half0260_check, HalfGeometryData.Hexagon.Block014.half0260_plan_check,
    GramData.Hexagon.Block015.half0261_check, GramData.Hexagon.Block015.half0261_role_check,
    HalfGeometryData.Hexagon.Block015.half0261_check, HalfGeometryData.Hexagon.Block015.half0261_plan_check,
    GramData.Hexagon.Block015.half0262_check, GramData.Hexagon.Block015.half0262_role_check,
    HalfGeometryData.Hexagon.Block015.half0262_check, HalfGeometryData.Hexagon.Block015.half0262_plan_check,
    GramData.Hexagon.Block015.half0263_check, GramData.Hexagon.Block015.half0263_role_check,
    HalfGeometryData.Hexagon.Block015.half0263_check, HalfGeometryData.Hexagon.Block015.half0263_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block010
