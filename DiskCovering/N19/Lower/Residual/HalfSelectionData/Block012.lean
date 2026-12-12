module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block016
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block017
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block012
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨96, 1, .bounds ⟨GramData.Hexagon.Block016.half0288, GramData.Hexagon.Block016.half0288Geometry, HalfGeometryData.Hexagon.Block016.half0288, HalfGeometryData.Hexagon.Block016.half0288Plan⟩ ⟨GramData.Hexagon.Block016.half0289, GramData.Hexagon.Block016.half0289Geometry, HalfGeometryData.Hexagon.Block016.half0289, HalfGeometryData.Hexagon.Block016.half0289Plan⟩⟩, -- case0192
  ⟨96, 2, .bounds ⟨GramData.Hexagon.Block016.half0288, GramData.Hexagon.Block016.half0288Geometry, HalfGeometryData.Hexagon.Block016.half0288, HalfGeometryData.Hexagon.Block016.half0288Plan⟩ ⟨GramData.Hexagon.Block016.half0290, GramData.Hexagon.Block016.half0290Geometry, HalfGeometryData.Hexagon.Block016.half0290, HalfGeometryData.Hexagon.Block016.half0290Plan⟩⟩, -- case0193
  ⟨97, 1, .bounds ⟨GramData.Hexagon.Block016.half0291, GramData.Hexagon.Block016.half0291Geometry, HalfGeometryData.Hexagon.Block016.half0291, HalfGeometryData.Hexagon.Block016.half0291Plan⟩ ⟨GramData.Hexagon.Block016.half0292, GramData.Hexagon.Block016.half0292Geometry, HalfGeometryData.Hexagon.Block016.half0292, HalfGeometryData.Hexagon.Block016.half0292Plan⟩⟩, -- case0194
  ⟨97, 2, .bounds ⟨GramData.Hexagon.Block016.half0291, GramData.Hexagon.Block016.half0291Geometry, HalfGeometryData.Hexagon.Block016.half0291, HalfGeometryData.Hexagon.Block016.half0291Plan⟩ ⟨GramData.Hexagon.Block016.half0293, GramData.Hexagon.Block016.half0293Geometry, HalfGeometryData.Hexagon.Block016.half0293, HalfGeometryData.Hexagon.Block016.half0293Plan⟩⟩, -- case0195
  ⟨98, 1, .bounds ⟨GramData.Hexagon.Block016.half0294, GramData.Hexagon.Block016.half0294Geometry, HalfGeometryData.Hexagon.Block016.half0294, HalfGeometryData.Hexagon.Block016.half0294Plan⟩ ⟨GramData.Hexagon.Block016.half0295, GramData.Hexagon.Block016.half0295Geometry, HalfGeometryData.Hexagon.Block016.half0295, HalfGeometryData.Hexagon.Block016.half0295Plan⟩⟩, -- case0196
  ⟨98, 2, .bounds ⟨GramData.Hexagon.Block016.half0294, GramData.Hexagon.Block016.half0294Geometry, HalfGeometryData.Hexagon.Block016.half0294, HalfGeometryData.Hexagon.Block016.half0294Plan⟩ ⟨GramData.Hexagon.Block017.half0296, GramData.Hexagon.Block017.half0296Geometry, HalfGeometryData.Hexagon.Block017.half0296, HalfGeometryData.Hexagon.Block017.half0296Plan⟩⟩, -- case0197
  ⟨99, 1, .bounds ⟨GramData.Hexagon.Block017.half0297, GramData.Hexagon.Block017.half0297Geometry, HalfGeometryData.Hexagon.Block017.half0297, HalfGeometryData.Hexagon.Block017.half0297Plan⟩ ⟨GramData.Hexagon.Block017.half0298, GramData.Hexagon.Block017.half0298Geometry, HalfGeometryData.Hexagon.Block017.half0298, HalfGeometryData.Hexagon.Block017.half0298Plan⟩⟩, -- case0198
  ⟨99, 2, .bounds ⟨GramData.Hexagon.Block017.half0297, GramData.Hexagon.Block017.half0297Geometry, HalfGeometryData.Hexagon.Block017.half0297, HalfGeometryData.Hexagon.Block017.half0297Plan⟩ ⟨GramData.Hexagon.Block017.half0299, GramData.Hexagon.Block017.half0299Geometry, HalfGeometryData.Hexagon.Block017.half0299, HalfGeometryData.Hexagon.Block017.half0299Plan⟩⟩, -- case0199
  ⟨100, 1, .bounds ⟨GramData.Hexagon.Block017.half0300, GramData.Hexagon.Block017.half0300Geometry, HalfGeometryData.Hexagon.Block017.half0300, HalfGeometryData.Hexagon.Block017.half0300Plan⟩ ⟨GramData.Hexagon.Block017.half0301, GramData.Hexagon.Block017.half0301Geometry, HalfGeometryData.Hexagon.Block017.half0301, HalfGeometryData.Hexagon.Block017.half0301Plan⟩⟩, -- case0200
  ⟨100, 2, .bounds ⟨GramData.Hexagon.Block017.half0300, GramData.Hexagon.Block017.half0300Geometry, HalfGeometryData.Hexagon.Block017.half0300, HalfGeometryData.Hexagon.Block017.half0300Plan⟩ ⟨GramData.Hexagon.Block017.half0302, GramData.Hexagon.Block017.half0302Geometry, HalfGeometryData.Hexagon.Block017.half0302, HalfGeometryData.Hexagon.Block017.half0302Plan⟩⟩, -- case0201
  ⟨101, 1, .bounds ⟨GramData.Hexagon.Block017.half0303, GramData.Hexagon.Block017.half0303Geometry, HalfGeometryData.Hexagon.Block017.half0303, HalfGeometryData.Hexagon.Block017.half0303Plan⟩ ⟨GramData.Hexagon.Block017.half0304, GramData.Hexagon.Block017.half0304Geometry, HalfGeometryData.Hexagon.Block017.half0304, HalfGeometryData.Hexagon.Block017.half0304Plan⟩⟩, -- case0202
  ⟨101, 2, .bounds ⟨GramData.Hexagon.Block017.half0303, GramData.Hexagon.Block017.half0303Geometry, HalfGeometryData.Hexagon.Block017.half0303, HalfGeometryData.Hexagon.Block017.half0303Plan⟩ ⟨GramData.Hexagon.Block017.half0305, GramData.Hexagon.Block017.half0305Geometry, HalfGeometryData.Hexagon.Block017.half0305, HalfGeometryData.Hexagon.Block017.half0305Plan⟩⟩, -- case0203
  ⟨102, 1, .bounds ⟨GramData.Hexagon.Block017.half0306, GramData.Hexagon.Block017.half0306Geometry, HalfGeometryData.Hexagon.Block017.half0306, HalfGeometryData.Hexagon.Block017.half0306Plan⟩ ⟨GramData.Hexagon.Block017.half0307, GramData.Hexagon.Block017.half0307Geometry, HalfGeometryData.Hexagon.Block017.half0307, HalfGeometryData.Hexagon.Block017.half0307Plan⟩⟩, -- case0204
  ⟨102, 2, .bounds ⟨GramData.Hexagon.Block017.half0306, GramData.Hexagon.Block017.half0306Geometry, HalfGeometryData.Hexagon.Block017.half0306, HalfGeometryData.Hexagon.Block017.half0306Plan⟩ ⟨GramData.Hexagon.Block017.half0308, GramData.Hexagon.Block017.half0308Geometry, HalfGeometryData.Hexagon.Block017.half0308, HalfGeometryData.Hexagon.Block017.half0308Plan⟩⟩, -- case0205
  ⟨103, 1, .bounds ⟨GramData.Hexagon.Block017.half0309, GramData.Hexagon.Block017.half0309Geometry, HalfGeometryData.Hexagon.Block017.half0309, HalfGeometryData.Hexagon.Block017.half0309Plan⟩ ⟨GramData.Hexagon.Block017.half0310, GramData.Hexagon.Block017.half0310Geometry, HalfGeometryData.Hexagon.Block017.half0310, HalfGeometryData.Hexagon.Block017.half0310Plan⟩⟩, -- case0206
  ⟨103, 2, .bounds ⟨GramData.Hexagon.Block017.half0309, GramData.Hexagon.Block017.half0309Geometry, HalfGeometryData.Hexagon.Block017.half0309, HalfGeometryData.Hexagon.Block017.half0309Plan⟩ ⟨GramData.Hexagon.Block017.half0311, GramData.Hexagon.Block017.half0311Geometry, HalfGeometryData.Hexagon.Block017.half0311, HalfGeometryData.Hexagon.Block017.half0311Plan⟩⟩ -- case0207
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block016.half0288_check, GramData.Hexagon.Block016.half0288_role_check,
    HalfGeometryData.Hexagon.Block016.half0288_check, HalfGeometryData.Hexagon.Block016.half0288_plan_check,
    GramData.Hexagon.Block016.half0289_check, GramData.Hexagon.Block016.half0289_role_check,
    HalfGeometryData.Hexagon.Block016.half0289_check, HalfGeometryData.Hexagon.Block016.half0289_plan_check,
    GramData.Hexagon.Block016.half0290_check, GramData.Hexagon.Block016.half0290_role_check,
    HalfGeometryData.Hexagon.Block016.half0290_check, HalfGeometryData.Hexagon.Block016.half0290_plan_check,
    GramData.Hexagon.Block016.half0291_check, GramData.Hexagon.Block016.half0291_role_check,
    HalfGeometryData.Hexagon.Block016.half0291_check, HalfGeometryData.Hexagon.Block016.half0291_plan_check,
    GramData.Hexagon.Block016.half0292_check, GramData.Hexagon.Block016.half0292_role_check,
    HalfGeometryData.Hexagon.Block016.half0292_check, HalfGeometryData.Hexagon.Block016.half0292_plan_check,
    GramData.Hexagon.Block016.half0293_check, GramData.Hexagon.Block016.half0293_role_check,
    HalfGeometryData.Hexagon.Block016.half0293_check, HalfGeometryData.Hexagon.Block016.half0293_plan_check,
    GramData.Hexagon.Block016.half0294_check, GramData.Hexagon.Block016.half0294_role_check,
    HalfGeometryData.Hexagon.Block016.half0294_check, HalfGeometryData.Hexagon.Block016.half0294_plan_check,
    GramData.Hexagon.Block016.half0295_check, GramData.Hexagon.Block016.half0295_role_check,
    HalfGeometryData.Hexagon.Block016.half0295_check, HalfGeometryData.Hexagon.Block016.half0295_plan_check,
    GramData.Hexagon.Block017.half0296_check, GramData.Hexagon.Block017.half0296_role_check,
    HalfGeometryData.Hexagon.Block017.half0296_check, HalfGeometryData.Hexagon.Block017.half0296_plan_check,
    GramData.Hexagon.Block017.half0297_check, GramData.Hexagon.Block017.half0297_role_check,
    HalfGeometryData.Hexagon.Block017.half0297_check, HalfGeometryData.Hexagon.Block017.half0297_plan_check,
    GramData.Hexagon.Block017.half0298_check, GramData.Hexagon.Block017.half0298_role_check,
    HalfGeometryData.Hexagon.Block017.half0298_check, HalfGeometryData.Hexagon.Block017.half0298_plan_check,
    GramData.Hexagon.Block017.half0299_check, GramData.Hexagon.Block017.half0299_role_check,
    HalfGeometryData.Hexagon.Block017.half0299_check, HalfGeometryData.Hexagon.Block017.half0299_plan_check,
    GramData.Hexagon.Block017.half0300_check, GramData.Hexagon.Block017.half0300_role_check,
    HalfGeometryData.Hexagon.Block017.half0300_check, HalfGeometryData.Hexagon.Block017.half0300_plan_check,
    GramData.Hexagon.Block017.half0301_check, GramData.Hexagon.Block017.half0301_role_check,
    HalfGeometryData.Hexagon.Block017.half0301_check, HalfGeometryData.Hexagon.Block017.half0301_plan_check,
    GramData.Hexagon.Block017.half0302_check, GramData.Hexagon.Block017.half0302_role_check,
    HalfGeometryData.Hexagon.Block017.half0302_check, HalfGeometryData.Hexagon.Block017.half0302_plan_check,
    GramData.Hexagon.Block017.half0303_check, GramData.Hexagon.Block017.half0303_role_check,
    HalfGeometryData.Hexagon.Block017.half0303_check, HalfGeometryData.Hexagon.Block017.half0303_plan_check,
    GramData.Hexagon.Block017.half0304_check, GramData.Hexagon.Block017.half0304_role_check,
    HalfGeometryData.Hexagon.Block017.half0304_check, HalfGeometryData.Hexagon.Block017.half0304_plan_check,
    GramData.Hexagon.Block017.half0305_check, GramData.Hexagon.Block017.half0305_role_check,
    HalfGeometryData.Hexagon.Block017.half0305_check, HalfGeometryData.Hexagon.Block017.half0305_plan_check,
    GramData.Hexagon.Block017.half0306_check, GramData.Hexagon.Block017.half0306_role_check,
    HalfGeometryData.Hexagon.Block017.half0306_check, HalfGeometryData.Hexagon.Block017.half0306_plan_check,
    GramData.Hexagon.Block017.half0307_check, GramData.Hexagon.Block017.half0307_role_check,
    HalfGeometryData.Hexagon.Block017.half0307_check, HalfGeometryData.Hexagon.Block017.half0307_plan_check,
    GramData.Hexagon.Block017.half0308_check, GramData.Hexagon.Block017.half0308_role_check,
    HalfGeometryData.Hexagon.Block017.half0308_check, HalfGeometryData.Hexagon.Block017.half0308_plan_check,
    GramData.Hexagon.Block017.half0309_check, GramData.Hexagon.Block017.half0309_role_check,
    HalfGeometryData.Hexagon.Block017.half0309_check, HalfGeometryData.Hexagon.Block017.half0309_plan_check,
    GramData.Hexagon.Block017.half0310_check, GramData.Hexagon.Block017.half0310_role_check,
    HalfGeometryData.Hexagon.Block017.half0310_check, HalfGeometryData.Hexagon.Block017.half0310_plan_check,
    GramData.Hexagon.Block017.half0311_check, GramData.Hexagon.Block017.half0311_role_check,
    HalfGeometryData.Hexagon.Block017.half0311_check, HalfGeometryData.Hexagon.Block017.half0311_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block012
