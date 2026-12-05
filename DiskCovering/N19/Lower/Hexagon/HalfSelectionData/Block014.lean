module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block019
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block020
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block014
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨112, 1, .bounds ⟨GramData.Block019.half0336, GramData.Block019.half0336Geometry, HalfGeometryData.Block019.half0336, HalfGeometryData.Block019.half0336Plan⟩ ⟨GramData.Block019.half0337, GramData.Block019.half0337Geometry, HalfGeometryData.Block019.half0337, HalfGeometryData.Block019.half0337Plan⟩⟩, -- case0224
  ⟨112, 2, .bounds ⟨GramData.Block019.half0336, GramData.Block019.half0336Geometry, HalfGeometryData.Block019.half0336, HalfGeometryData.Block019.half0336Plan⟩ ⟨GramData.Block019.half0338, GramData.Block019.half0338Geometry, HalfGeometryData.Block019.half0338, HalfGeometryData.Block019.half0338Plan⟩⟩, -- case0225
  ⟨113, 1, .bounds ⟨GramData.Block019.half0339, GramData.Block019.half0339Geometry, HalfGeometryData.Block019.half0339, HalfGeometryData.Block019.half0339Plan⟩ ⟨GramData.Block019.half0340, GramData.Block019.half0340Geometry, HalfGeometryData.Block019.half0340, HalfGeometryData.Block019.half0340Plan⟩⟩, -- case0226
  ⟨113, 2, .bounds ⟨GramData.Block019.half0339, GramData.Block019.half0339Geometry, HalfGeometryData.Block019.half0339, HalfGeometryData.Block019.half0339Plan⟩ ⟨GramData.Block019.half0341, GramData.Block019.half0341Geometry, HalfGeometryData.Block019.half0341, HalfGeometryData.Block019.half0341Plan⟩⟩, -- case0227
  ⟨114, 1, .bounds ⟨GramData.Block019.half0342, GramData.Block019.half0342Geometry, HalfGeometryData.Block019.half0342, HalfGeometryData.Block019.half0342Plan⟩ ⟨GramData.Block019.half0343, GramData.Block019.half0343Geometry, HalfGeometryData.Block019.half0343, HalfGeometryData.Block019.half0343Plan⟩⟩, -- case0228
  ⟨114, 2, .bounds ⟨GramData.Block019.half0342, GramData.Block019.half0342Geometry, HalfGeometryData.Block019.half0342, HalfGeometryData.Block019.half0342Plan⟩ ⟨GramData.Block020.half0344, GramData.Block020.half0344Geometry, HalfGeometryData.Block020.half0344, HalfGeometryData.Block020.half0344Plan⟩⟩, -- case0229
  ⟨115, 1, .bounds ⟨GramData.Block020.half0345, GramData.Block020.half0345Geometry, HalfGeometryData.Block020.half0345, HalfGeometryData.Block020.half0345Plan⟩ ⟨GramData.Block020.half0346, GramData.Block020.half0346Geometry, HalfGeometryData.Block020.half0346, HalfGeometryData.Block020.half0346Plan⟩⟩, -- case0230
  ⟨115, 2, .bounds ⟨GramData.Block020.half0345, GramData.Block020.half0345Geometry, HalfGeometryData.Block020.half0345, HalfGeometryData.Block020.half0345Plan⟩ ⟨GramData.Block020.half0347, GramData.Block020.half0347Geometry, HalfGeometryData.Block020.half0347, HalfGeometryData.Block020.half0347Plan⟩⟩, -- case0231
  ⟨116, 1, .bounds ⟨GramData.Block020.half0348, GramData.Block020.half0348Geometry, HalfGeometryData.Block020.half0348, HalfGeometryData.Block020.half0348Plan⟩ ⟨GramData.Block020.half0349, GramData.Block020.half0349Geometry, HalfGeometryData.Block020.half0349, HalfGeometryData.Block020.half0349Plan⟩⟩, -- case0232
  ⟨116, 2, .bounds ⟨GramData.Block020.half0348, GramData.Block020.half0348Geometry, HalfGeometryData.Block020.half0348, HalfGeometryData.Block020.half0348Plan⟩ ⟨GramData.Block020.half0350, GramData.Block020.half0350Geometry, HalfGeometryData.Block020.half0350, HalfGeometryData.Block020.half0350Plan⟩⟩, -- case0233
  ⟨117, 1, .bounds ⟨GramData.Block020.half0351, GramData.Block020.half0351Geometry, HalfGeometryData.Block020.half0351, HalfGeometryData.Block020.half0351Plan⟩ ⟨GramData.Block020.half0352, GramData.Block020.half0352Geometry, HalfGeometryData.Block020.half0352, HalfGeometryData.Block020.half0352Plan⟩⟩, -- case0234
  ⟨117, 2, .bounds ⟨GramData.Block020.half0351, GramData.Block020.half0351Geometry, HalfGeometryData.Block020.half0351, HalfGeometryData.Block020.half0351Plan⟩ ⟨GramData.Block020.half0353, GramData.Block020.half0353Geometry, HalfGeometryData.Block020.half0353, HalfGeometryData.Block020.half0353Plan⟩⟩, -- case0235
  ⟨118, 1, .bounds ⟨GramData.Block020.half0354, GramData.Block020.half0354Geometry, HalfGeometryData.Block020.half0354, HalfGeometryData.Block020.half0354Plan⟩ ⟨GramData.Block020.half0355, GramData.Block020.half0355Geometry, HalfGeometryData.Block020.half0355, HalfGeometryData.Block020.half0355Plan⟩⟩, -- case0236
  ⟨118, 2, .bounds ⟨GramData.Block020.half0354, GramData.Block020.half0354Geometry, HalfGeometryData.Block020.half0354, HalfGeometryData.Block020.half0354Plan⟩ ⟨GramData.Block020.half0356, GramData.Block020.half0356Geometry, HalfGeometryData.Block020.half0356, HalfGeometryData.Block020.half0356Plan⟩⟩, -- case0237
  ⟨119, 1, .bounds ⟨GramData.Block020.half0357, GramData.Block020.half0357Geometry, HalfGeometryData.Block020.half0357, HalfGeometryData.Block020.half0357Plan⟩ ⟨GramData.Block020.half0358, GramData.Block020.half0358Geometry, HalfGeometryData.Block020.half0358, HalfGeometryData.Block020.half0358Plan⟩⟩, -- case0238
  ⟨119, 2, .bounds ⟨GramData.Block020.half0357, GramData.Block020.half0357Geometry, HalfGeometryData.Block020.half0357, HalfGeometryData.Block020.half0357Plan⟩ ⟨GramData.Block020.half0359, GramData.Block020.half0359Geometry, HalfGeometryData.Block020.half0359, HalfGeometryData.Block020.half0359Plan⟩⟩ -- case0239
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block019.half0336_check, GramData.Block019.half0336_role_check,
    HalfGeometryData.Block019.half0336_check, HalfGeometryData.Block019.half0336_plan_check,
    GramData.Block019.half0337_check, GramData.Block019.half0337_role_check,
    HalfGeometryData.Block019.half0337_check, HalfGeometryData.Block019.half0337_plan_check,
    GramData.Block019.half0338_check, GramData.Block019.half0338_role_check,
    HalfGeometryData.Block019.half0338_check, HalfGeometryData.Block019.half0338_plan_check,
    GramData.Block019.half0339_check, GramData.Block019.half0339_role_check,
    HalfGeometryData.Block019.half0339_check, HalfGeometryData.Block019.half0339_plan_check,
    GramData.Block019.half0340_check, GramData.Block019.half0340_role_check,
    HalfGeometryData.Block019.half0340_check, HalfGeometryData.Block019.half0340_plan_check,
    GramData.Block019.half0341_check, GramData.Block019.half0341_role_check,
    HalfGeometryData.Block019.half0341_check, HalfGeometryData.Block019.half0341_plan_check,
    GramData.Block019.half0342_check, GramData.Block019.half0342_role_check,
    HalfGeometryData.Block019.half0342_check, HalfGeometryData.Block019.half0342_plan_check,
    GramData.Block019.half0343_check, GramData.Block019.half0343_role_check,
    HalfGeometryData.Block019.half0343_check, HalfGeometryData.Block019.half0343_plan_check,
    GramData.Block020.half0344_check, GramData.Block020.half0344_role_check,
    HalfGeometryData.Block020.half0344_check, HalfGeometryData.Block020.half0344_plan_check,
    GramData.Block020.half0345_check, GramData.Block020.half0345_role_check,
    HalfGeometryData.Block020.half0345_check, HalfGeometryData.Block020.half0345_plan_check,
    GramData.Block020.half0346_check, GramData.Block020.half0346_role_check,
    HalfGeometryData.Block020.half0346_check, HalfGeometryData.Block020.half0346_plan_check,
    GramData.Block020.half0347_check, GramData.Block020.half0347_role_check,
    HalfGeometryData.Block020.half0347_check, HalfGeometryData.Block020.half0347_plan_check,
    GramData.Block020.half0348_check, GramData.Block020.half0348_role_check,
    HalfGeometryData.Block020.half0348_check, HalfGeometryData.Block020.half0348_plan_check,
    GramData.Block020.half0349_check, GramData.Block020.half0349_role_check,
    HalfGeometryData.Block020.half0349_check, HalfGeometryData.Block020.half0349_plan_check,
    GramData.Block020.half0350_check, GramData.Block020.half0350_role_check,
    HalfGeometryData.Block020.half0350_check, HalfGeometryData.Block020.half0350_plan_check,
    GramData.Block020.half0351_check, GramData.Block020.half0351_role_check,
    HalfGeometryData.Block020.half0351_check, HalfGeometryData.Block020.half0351_plan_check,
    GramData.Block020.half0352_check, GramData.Block020.half0352_role_check,
    HalfGeometryData.Block020.half0352_check, HalfGeometryData.Block020.half0352_plan_check,
    GramData.Block020.half0353_check, GramData.Block020.half0353_role_check,
    HalfGeometryData.Block020.half0353_check, HalfGeometryData.Block020.half0353_plan_check,
    GramData.Block020.half0354_check, GramData.Block020.half0354_role_check,
    HalfGeometryData.Block020.half0354_check, HalfGeometryData.Block020.half0354_plan_check,
    GramData.Block020.half0355_check, GramData.Block020.half0355_role_check,
    HalfGeometryData.Block020.half0355_check, HalfGeometryData.Block020.half0355_plan_check,
    GramData.Block020.half0356_check, GramData.Block020.half0356_role_check,
    HalfGeometryData.Block020.half0356_check, HalfGeometryData.Block020.half0356_plan_check,
    GramData.Block020.half0357_check, GramData.Block020.half0357_role_check,
    HalfGeometryData.Block020.half0357_check, HalfGeometryData.Block020.half0357_plan_check,
    GramData.Block020.half0358_check, GramData.Block020.half0358_role_check,
    HalfGeometryData.Block020.half0358_check, HalfGeometryData.Block020.half0358_plan_check,
    GramData.Block020.half0359_check, GramData.Block020.half0359_role_check,
    HalfGeometryData.Block020.half0359_check, HalfGeometryData.Block020.half0359_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block014
