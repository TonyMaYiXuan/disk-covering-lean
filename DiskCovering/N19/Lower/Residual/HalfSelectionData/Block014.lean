module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block019
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block020
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block014
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨112, 1, .bounds ⟨GramData.Hexagon.Block019.half0336, GramData.Hexagon.Block019.half0336Geometry, HalfGeometryData.Hexagon.Block019.half0336, HalfGeometryData.Hexagon.Block019.half0336Plan⟩ ⟨GramData.Hexagon.Block019.half0337, GramData.Hexagon.Block019.half0337Geometry, HalfGeometryData.Hexagon.Block019.half0337, HalfGeometryData.Hexagon.Block019.half0337Plan⟩⟩, -- case0224
  ⟨112, 2, .bounds ⟨GramData.Hexagon.Block019.half0336, GramData.Hexagon.Block019.half0336Geometry, HalfGeometryData.Hexagon.Block019.half0336, HalfGeometryData.Hexagon.Block019.half0336Plan⟩ ⟨GramData.Hexagon.Block019.half0338, GramData.Hexagon.Block019.half0338Geometry, HalfGeometryData.Hexagon.Block019.half0338, HalfGeometryData.Hexagon.Block019.half0338Plan⟩⟩, -- case0225
  ⟨113, 1, .bounds ⟨GramData.Hexagon.Block019.half0339, GramData.Hexagon.Block019.half0339Geometry, HalfGeometryData.Hexagon.Block019.half0339, HalfGeometryData.Hexagon.Block019.half0339Plan⟩ ⟨GramData.Hexagon.Block019.half0340, GramData.Hexagon.Block019.half0340Geometry, HalfGeometryData.Hexagon.Block019.half0340, HalfGeometryData.Hexagon.Block019.half0340Plan⟩⟩, -- case0226
  ⟨113, 2, .bounds ⟨GramData.Hexagon.Block019.half0339, GramData.Hexagon.Block019.half0339Geometry, HalfGeometryData.Hexagon.Block019.half0339, HalfGeometryData.Hexagon.Block019.half0339Plan⟩ ⟨GramData.Hexagon.Block019.half0341, GramData.Hexagon.Block019.half0341Geometry, HalfGeometryData.Hexagon.Block019.half0341, HalfGeometryData.Hexagon.Block019.half0341Plan⟩⟩, -- case0227
  ⟨114, 1, .bounds ⟨GramData.Hexagon.Block019.half0342, GramData.Hexagon.Block019.half0342Geometry, HalfGeometryData.Hexagon.Block019.half0342, HalfGeometryData.Hexagon.Block019.half0342Plan⟩ ⟨GramData.Hexagon.Block019.half0343, GramData.Hexagon.Block019.half0343Geometry, HalfGeometryData.Hexagon.Block019.half0343, HalfGeometryData.Hexagon.Block019.half0343Plan⟩⟩, -- case0228
  ⟨114, 2, .bounds ⟨GramData.Hexagon.Block019.half0342, GramData.Hexagon.Block019.half0342Geometry, HalfGeometryData.Hexagon.Block019.half0342, HalfGeometryData.Hexagon.Block019.half0342Plan⟩ ⟨GramData.Hexagon.Block020.half0344, GramData.Hexagon.Block020.half0344Geometry, HalfGeometryData.Hexagon.Block020.half0344, HalfGeometryData.Hexagon.Block020.half0344Plan⟩⟩, -- case0229
  ⟨115, 1, .bounds ⟨GramData.Hexagon.Block020.half0345, GramData.Hexagon.Block020.half0345Geometry, HalfGeometryData.Hexagon.Block020.half0345, HalfGeometryData.Hexagon.Block020.half0345Plan⟩ ⟨GramData.Hexagon.Block020.half0346, GramData.Hexagon.Block020.half0346Geometry, HalfGeometryData.Hexagon.Block020.half0346, HalfGeometryData.Hexagon.Block020.half0346Plan⟩⟩, -- case0230
  ⟨115, 2, .bounds ⟨GramData.Hexagon.Block020.half0345, GramData.Hexagon.Block020.half0345Geometry, HalfGeometryData.Hexagon.Block020.half0345, HalfGeometryData.Hexagon.Block020.half0345Plan⟩ ⟨GramData.Hexagon.Block020.half0347, GramData.Hexagon.Block020.half0347Geometry, HalfGeometryData.Hexagon.Block020.half0347, HalfGeometryData.Hexagon.Block020.half0347Plan⟩⟩, -- case0231
  ⟨116, 1, .bounds ⟨GramData.Hexagon.Block020.half0348, GramData.Hexagon.Block020.half0348Geometry, HalfGeometryData.Hexagon.Block020.half0348, HalfGeometryData.Hexagon.Block020.half0348Plan⟩ ⟨GramData.Hexagon.Block020.half0349, GramData.Hexagon.Block020.half0349Geometry, HalfGeometryData.Hexagon.Block020.half0349, HalfGeometryData.Hexagon.Block020.half0349Plan⟩⟩, -- case0232
  ⟨116, 2, .bounds ⟨GramData.Hexagon.Block020.half0348, GramData.Hexagon.Block020.half0348Geometry, HalfGeometryData.Hexagon.Block020.half0348, HalfGeometryData.Hexagon.Block020.half0348Plan⟩ ⟨GramData.Hexagon.Block020.half0350, GramData.Hexagon.Block020.half0350Geometry, HalfGeometryData.Hexagon.Block020.half0350, HalfGeometryData.Hexagon.Block020.half0350Plan⟩⟩, -- case0233
  ⟨117, 1, .bounds ⟨GramData.Hexagon.Block020.half0351, GramData.Hexagon.Block020.half0351Geometry, HalfGeometryData.Hexagon.Block020.half0351, HalfGeometryData.Hexagon.Block020.half0351Plan⟩ ⟨GramData.Hexagon.Block020.half0352, GramData.Hexagon.Block020.half0352Geometry, HalfGeometryData.Hexagon.Block020.half0352, HalfGeometryData.Hexagon.Block020.half0352Plan⟩⟩, -- case0234
  ⟨117, 2, .bounds ⟨GramData.Hexagon.Block020.half0351, GramData.Hexagon.Block020.half0351Geometry, HalfGeometryData.Hexagon.Block020.half0351, HalfGeometryData.Hexagon.Block020.half0351Plan⟩ ⟨GramData.Hexagon.Block020.half0353, GramData.Hexagon.Block020.half0353Geometry, HalfGeometryData.Hexagon.Block020.half0353, HalfGeometryData.Hexagon.Block020.half0353Plan⟩⟩, -- case0235
  ⟨118, 1, .bounds ⟨GramData.Hexagon.Block020.half0354, GramData.Hexagon.Block020.half0354Geometry, HalfGeometryData.Hexagon.Block020.half0354, HalfGeometryData.Hexagon.Block020.half0354Plan⟩ ⟨GramData.Hexagon.Block020.half0355, GramData.Hexagon.Block020.half0355Geometry, HalfGeometryData.Hexagon.Block020.half0355, HalfGeometryData.Hexagon.Block020.half0355Plan⟩⟩, -- case0236
  ⟨118, 2, .bounds ⟨GramData.Hexagon.Block020.half0354, GramData.Hexagon.Block020.half0354Geometry, HalfGeometryData.Hexagon.Block020.half0354, HalfGeometryData.Hexagon.Block020.half0354Plan⟩ ⟨GramData.Hexagon.Block020.half0356, GramData.Hexagon.Block020.half0356Geometry, HalfGeometryData.Hexagon.Block020.half0356, HalfGeometryData.Hexagon.Block020.half0356Plan⟩⟩, -- case0237
  ⟨119, 1, .bounds ⟨GramData.Hexagon.Block020.half0357, GramData.Hexagon.Block020.half0357Geometry, HalfGeometryData.Hexagon.Block020.half0357, HalfGeometryData.Hexagon.Block020.half0357Plan⟩ ⟨GramData.Hexagon.Block020.half0358, GramData.Hexagon.Block020.half0358Geometry, HalfGeometryData.Hexagon.Block020.half0358, HalfGeometryData.Hexagon.Block020.half0358Plan⟩⟩, -- case0238
  ⟨119, 2, .bounds ⟨GramData.Hexagon.Block020.half0357, GramData.Hexagon.Block020.half0357Geometry, HalfGeometryData.Hexagon.Block020.half0357, HalfGeometryData.Hexagon.Block020.half0357Plan⟩ ⟨GramData.Hexagon.Block020.half0359, GramData.Hexagon.Block020.half0359Geometry, HalfGeometryData.Hexagon.Block020.half0359, HalfGeometryData.Hexagon.Block020.half0359Plan⟩⟩ -- case0239
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block019.half0336_check, GramData.Hexagon.Block019.half0336_role_check,
    HalfGeometryData.Hexagon.Block019.half0336_check, HalfGeometryData.Hexagon.Block019.half0336_plan_check,
    GramData.Hexagon.Block019.half0337_check, GramData.Hexagon.Block019.half0337_role_check,
    HalfGeometryData.Hexagon.Block019.half0337_check, HalfGeometryData.Hexagon.Block019.half0337_plan_check,
    GramData.Hexagon.Block019.half0338_check, GramData.Hexagon.Block019.half0338_role_check,
    HalfGeometryData.Hexagon.Block019.half0338_check, HalfGeometryData.Hexagon.Block019.half0338_plan_check,
    GramData.Hexagon.Block019.half0339_check, GramData.Hexagon.Block019.half0339_role_check,
    HalfGeometryData.Hexagon.Block019.half0339_check, HalfGeometryData.Hexagon.Block019.half0339_plan_check,
    GramData.Hexagon.Block019.half0340_check, GramData.Hexagon.Block019.half0340_role_check,
    HalfGeometryData.Hexagon.Block019.half0340_check, HalfGeometryData.Hexagon.Block019.half0340_plan_check,
    GramData.Hexagon.Block019.half0341_check, GramData.Hexagon.Block019.half0341_role_check,
    HalfGeometryData.Hexagon.Block019.half0341_check, HalfGeometryData.Hexagon.Block019.half0341_plan_check,
    GramData.Hexagon.Block019.half0342_check, GramData.Hexagon.Block019.half0342_role_check,
    HalfGeometryData.Hexagon.Block019.half0342_check, HalfGeometryData.Hexagon.Block019.half0342_plan_check,
    GramData.Hexagon.Block019.half0343_check, GramData.Hexagon.Block019.half0343_role_check,
    HalfGeometryData.Hexagon.Block019.half0343_check, HalfGeometryData.Hexagon.Block019.half0343_plan_check,
    GramData.Hexagon.Block020.half0344_check, GramData.Hexagon.Block020.half0344_role_check,
    HalfGeometryData.Hexagon.Block020.half0344_check, HalfGeometryData.Hexagon.Block020.half0344_plan_check,
    GramData.Hexagon.Block020.half0345_check, GramData.Hexagon.Block020.half0345_role_check,
    HalfGeometryData.Hexagon.Block020.half0345_check, HalfGeometryData.Hexagon.Block020.half0345_plan_check,
    GramData.Hexagon.Block020.half0346_check, GramData.Hexagon.Block020.half0346_role_check,
    HalfGeometryData.Hexagon.Block020.half0346_check, HalfGeometryData.Hexagon.Block020.half0346_plan_check,
    GramData.Hexagon.Block020.half0347_check, GramData.Hexagon.Block020.half0347_role_check,
    HalfGeometryData.Hexagon.Block020.half0347_check, HalfGeometryData.Hexagon.Block020.half0347_plan_check,
    GramData.Hexagon.Block020.half0348_check, GramData.Hexagon.Block020.half0348_role_check,
    HalfGeometryData.Hexagon.Block020.half0348_check, HalfGeometryData.Hexagon.Block020.half0348_plan_check,
    GramData.Hexagon.Block020.half0349_check, GramData.Hexagon.Block020.half0349_role_check,
    HalfGeometryData.Hexagon.Block020.half0349_check, HalfGeometryData.Hexagon.Block020.half0349_plan_check,
    GramData.Hexagon.Block020.half0350_check, GramData.Hexagon.Block020.half0350_role_check,
    HalfGeometryData.Hexagon.Block020.half0350_check, HalfGeometryData.Hexagon.Block020.half0350_plan_check,
    GramData.Hexagon.Block020.half0351_check, GramData.Hexagon.Block020.half0351_role_check,
    HalfGeometryData.Hexagon.Block020.half0351_check, HalfGeometryData.Hexagon.Block020.half0351_plan_check,
    GramData.Hexagon.Block020.half0352_check, GramData.Hexagon.Block020.half0352_role_check,
    HalfGeometryData.Hexagon.Block020.half0352_check, HalfGeometryData.Hexagon.Block020.half0352_plan_check,
    GramData.Hexagon.Block020.half0353_check, GramData.Hexagon.Block020.half0353_role_check,
    HalfGeometryData.Hexagon.Block020.half0353_check, HalfGeometryData.Hexagon.Block020.half0353_plan_check,
    GramData.Hexagon.Block020.half0354_check, GramData.Hexagon.Block020.half0354_role_check,
    HalfGeometryData.Hexagon.Block020.half0354_check, HalfGeometryData.Hexagon.Block020.half0354_plan_check,
    GramData.Hexagon.Block020.half0355_check, GramData.Hexagon.Block020.half0355_role_check,
    HalfGeometryData.Hexagon.Block020.half0355_check, HalfGeometryData.Hexagon.Block020.half0355_plan_check,
    GramData.Hexagon.Block020.half0356_check, GramData.Hexagon.Block020.half0356_role_check,
    HalfGeometryData.Hexagon.Block020.half0356_check, HalfGeometryData.Hexagon.Block020.half0356_plan_check,
    GramData.Hexagon.Block020.half0357_check, GramData.Hexagon.Block020.half0357_role_check,
    HalfGeometryData.Hexagon.Block020.half0357_check, HalfGeometryData.Hexagon.Block020.half0357_plan_check,
    GramData.Hexagon.Block020.half0358_check, GramData.Hexagon.Block020.half0358_role_check,
    HalfGeometryData.Hexagon.Block020.half0358_check, HalfGeometryData.Hexagon.Block020.half0358_plan_check,
    GramData.Hexagon.Block020.half0359_check, GramData.Hexagon.Block020.half0359_role_check,
    HalfGeometryData.Hexagon.Block020.half0359_check, HalfGeometryData.Hexagon.Block020.half0359_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block014
