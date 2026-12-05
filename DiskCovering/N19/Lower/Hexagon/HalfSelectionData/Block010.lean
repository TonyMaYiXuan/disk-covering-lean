module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block013
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block014
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block015
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block010
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨80, 1, .bounds ⟨GramData.Block013.half0240, GramData.Block013.half0240Geometry, HalfGeometryData.Block013.half0240, HalfGeometryData.Block013.half0240Plan⟩ ⟨GramData.Block013.half0241, GramData.Block013.half0241Geometry, HalfGeometryData.Block013.half0241, HalfGeometryData.Block013.half0241Plan⟩⟩, -- case0160
  ⟨80, 2, .bounds ⟨GramData.Block013.half0240, GramData.Block013.half0240Geometry, HalfGeometryData.Block013.half0240, HalfGeometryData.Block013.half0240Plan⟩ ⟨GramData.Block013.half0242, GramData.Block013.half0242Geometry, HalfGeometryData.Block013.half0242, HalfGeometryData.Block013.half0242Plan⟩⟩, -- case0161
  ⟨81, 1, .bounds ⟨GramData.Block013.half0243, GramData.Block013.half0243Geometry, HalfGeometryData.Block013.half0243, HalfGeometryData.Block013.half0243Plan⟩ ⟨GramData.Block013.half0244, GramData.Block013.half0244Geometry, HalfGeometryData.Block013.half0244, HalfGeometryData.Block013.half0244Plan⟩⟩, -- case0162
  ⟨81, 2, .bounds ⟨GramData.Block013.half0243, GramData.Block013.half0243Geometry, HalfGeometryData.Block013.half0243, HalfGeometryData.Block013.half0243Plan⟩ ⟨GramData.Block014.half0245, GramData.Block014.half0245Geometry, HalfGeometryData.Block014.half0245, HalfGeometryData.Block014.half0245Plan⟩⟩, -- case0163
  ⟨82, 1, .bounds ⟨GramData.Block014.half0246, GramData.Block014.half0246Geometry, HalfGeometryData.Block014.half0246, HalfGeometryData.Block014.half0246Plan⟩ ⟨GramData.Block014.half0247, GramData.Block014.half0247Geometry, HalfGeometryData.Block014.half0247, HalfGeometryData.Block014.half0247Plan⟩⟩, -- case0164
  ⟨82, 2, .bounds ⟨GramData.Block014.half0246, GramData.Block014.half0246Geometry, HalfGeometryData.Block014.half0246, HalfGeometryData.Block014.half0246Plan⟩ ⟨GramData.Block014.half0248, GramData.Block014.half0248Geometry, HalfGeometryData.Block014.half0248, HalfGeometryData.Block014.half0248Plan⟩⟩, -- case0165
  ⟨83, 1, .bounds ⟨GramData.Block014.half0249, GramData.Block014.half0249Geometry, HalfGeometryData.Block014.half0249, HalfGeometryData.Block014.half0249Plan⟩ ⟨GramData.Block014.half0250, GramData.Block014.half0250Geometry, HalfGeometryData.Block014.half0250, HalfGeometryData.Block014.half0250Plan⟩⟩, -- case0166
  ⟨83, 2, .bounds ⟨GramData.Block014.half0249, GramData.Block014.half0249Geometry, HalfGeometryData.Block014.half0249, HalfGeometryData.Block014.half0249Plan⟩ ⟨GramData.Block014.half0251, GramData.Block014.half0251Geometry, HalfGeometryData.Block014.half0251, HalfGeometryData.Block014.half0251Plan⟩⟩, -- case0167
  ⟨84, 1, .bounds ⟨GramData.Block014.half0252, GramData.Block014.half0252Geometry, HalfGeometryData.Block014.half0252, HalfGeometryData.Block014.half0252Plan⟩ ⟨GramData.Block014.half0253, GramData.Block014.half0253Geometry, HalfGeometryData.Block014.half0253, HalfGeometryData.Block014.half0253Plan⟩⟩, -- case0168
  ⟨84, 2, .bounds ⟨GramData.Block014.half0252, GramData.Block014.half0252Geometry, HalfGeometryData.Block014.half0252, HalfGeometryData.Block014.half0252Plan⟩ ⟨GramData.Block014.half0254, GramData.Block014.half0254Geometry, HalfGeometryData.Block014.half0254, HalfGeometryData.Block014.half0254Plan⟩⟩, -- case0169
  ⟨85, 1, .bounds ⟨GramData.Block014.half0255, GramData.Block014.half0255Geometry, HalfGeometryData.Block014.half0255, HalfGeometryData.Block014.half0255Plan⟩ ⟨GramData.Block014.half0256, GramData.Block014.half0256Geometry, HalfGeometryData.Block014.half0256, HalfGeometryData.Block014.half0256Plan⟩⟩, -- case0170
  ⟨85, 2, .bounds ⟨GramData.Block014.half0255, GramData.Block014.half0255Geometry, HalfGeometryData.Block014.half0255, HalfGeometryData.Block014.half0255Plan⟩ ⟨GramData.Block014.half0257, GramData.Block014.half0257Geometry, HalfGeometryData.Block014.half0257, HalfGeometryData.Block014.half0257Plan⟩⟩, -- case0171
  ⟨86, 1, .bounds ⟨GramData.Block014.half0258, GramData.Block014.half0258Geometry, HalfGeometryData.Block014.half0258, HalfGeometryData.Block014.half0258Plan⟩ ⟨GramData.Block014.half0259, GramData.Block014.half0259Geometry, HalfGeometryData.Block014.half0259, HalfGeometryData.Block014.half0259Plan⟩⟩, -- case0172
  ⟨86, 2, .bounds ⟨GramData.Block014.half0258, GramData.Block014.half0258Geometry, HalfGeometryData.Block014.half0258, HalfGeometryData.Block014.half0258Plan⟩ ⟨GramData.Block014.half0260, GramData.Block014.half0260Geometry, HalfGeometryData.Block014.half0260, HalfGeometryData.Block014.half0260Plan⟩⟩, -- case0173
  ⟨87, 1, .bounds ⟨GramData.Block015.half0261, GramData.Block015.half0261Geometry, HalfGeometryData.Block015.half0261, HalfGeometryData.Block015.half0261Plan⟩ ⟨GramData.Block015.half0262, GramData.Block015.half0262Geometry, HalfGeometryData.Block015.half0262, HalfGeometryData.Block015.half0262Plan⟩⟩, -- case0174
  ⟨87, 2, .bounds ⟨GramData.Block015.half0261, GramData.Block015.half0261Geometry, HalfGeometryData.Block015.half0261, HalfGeometryData.Block015.half0261Plan⟩ ⟨GramData.Block015.half0263, GramData.Block015.half0263Geometry, HalfGeometryData.Block015.half0263, HalfGeometryData.Block015.half0263Plan⟩⟩ -- case0175
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block013.half0240_check, GramData.Block013.half0240_role_check,
    HalfGeometryData.Block013.half0240_check, HalfGeometryData.Block013.half0240_plan_check,
    GramData.Block013.half0241_check, GramData.Block013.half0241_role_check,
    HalfGeometryData.Block013.half0241_check, HalfGeometryData.Block013.half0241_plan_check,
    GramData.Block013.half0242_check, GramData.Block013.half0242_role_check,
    HalfGeometryData.Block013.half0242_check, HalfGeometryData.Block013.half0242_plan_check,
    GramData.Block013.half0243_check, GramData.Block013.half0243_role_check,
    HalfGeometryData.Block013.half0243_check, HalfGeometryData.Block013.half0243_plan_check,
    GramData.Block013.half0244_check, GramData.Block013.half0244_role_check,
    HalfGeometryData.Block013.half0244_check, HalfGeometryData.Block013.half0244_plan_check,
    GramData.Block014.half0245_check, GramData.Block014.half0245_role_check,
    HalfGeometryData.Block014.half0245_check, HalfGeometryData.Block014.half0245_plan_check,
    GramData.Block014.half0246_check, GramData.Block014.half0246_role_check,
    HalfGeometryData.Block014.half0246_check, HalfGeometryData.Block014.half0246_plan_check,
    GramData.Block014.half0247_check, GramData.Block014.half0247_role_check,
    HalfGeometryData.Block014.half0247_check, HalfGeometryData.Block014.half0247_plan_check,
    GramData.Block014.half0248_check, GramData.Block014.half0248_role_check,
    HalfGeometryData.Block014.half0248_check, HalfGeometryData.Block014.half0248_plan_check,
    GramData.Block014.half0249_check, GramData.Block014.half0249_role_check,
    HalfGeometryData.Block014.half0249_check, HalfGeometryData.Block014.half0249_plan_check,
    GramData.Block014.half0250_check, GramData.Block014.half0250_role_check,
    HalfGeometryData.Block014.half0250_check, HalfGeometryData.Block014.half0250_plan_check,
    GramData.Block014.half0251_check, GramData.Block014.half0251_role_check,
    HalfGeometryData.Block014.half0251_check, HalfGeometryData.Block014.half0251_plan_check,
    GramData.Block014.half0252_check, GramData.Block014.half0252_role_check,
    HalfGeometryData.Block014.half0252_check, HalfGeometryData.Block014.half0252_plan_check,
    GramData.Block014.half0253_check, GramData.Block014.half0253_role_check,
    HalfGeometryData.Block014.half0253_check, HalfGeometryData.Block014.half0253_plan_check,
    GramData.Block014.half0254_check, GramData.Block014.half0254_role_check,
    HalfGeometryData.Block014.half0254_check, HalfGeometryData.Block014.half0254_plan_check,
    GramData.Block014.half0255_check, GramData.Block014.half0255_role_check,
    HalfGeometryData.Block014.half0255_check, HalfGeometryData.Block014.half0255_plan_check,
    GramData.Block014.half0256_check, GramData.Block014.half0256_role_check,
    HalfGeometryData.Block014.half0256_check, HalfGeometryData.Block014.half0256_plan_check,
    GramData.Block014.half0257_check, GramData.Block014.half0257_role_check,
    HalfGeometryData.Block014.half0257_check, HalfGeometryData.Block014.half0257_plan_check,
    GramData.Block014.half0258_check, GramData.Block014.half0258_role_check,
    HalfGeometryData.Block014.half0258_check, HalfGeometryData.Block014.half0258_plan_check,
    GramData.Block014.half0259_check, GramData.Block014.half0259_role_check,
    HalfGeometryData.Block014.half0259_check, HalfGeometryData.Block014.half0259_plan_check,
    GramData.Block014.half0260_check, GramData.Block014.half0260_role_check,
    HalfGeometryData.Block014.half0260_check, HalfGeometryData.Block014.half0260_plan_check,
    GramData.Block015.half0261_check, GramData.Block015.half0261_role_check,
    HalfGeometryData.Block015.half0261_check, HalfGeometryData.Block015.half0261_plan_check,
    GramData.Block015.half0262_check, GramData.Block015.half0262_role_check,
    HalfGeometryData.Block015.half0262_check, HalfGeometryData.Block015.half0262_plan_check,
    GramData.Block015.half0263_check, GramData.Block015.half0263_role_check,
    HalfGeometryData.Block015.half0263_check, HalfGeometryData.Block015.half0263_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block010
