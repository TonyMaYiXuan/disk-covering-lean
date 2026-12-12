module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block033
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block034
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block023
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨184, 1, .bounds ⟨GramData.Hexagon.Block033.half0552, GramData.Hexagon.Block033.half0552Geometry, HalfGeometryData.Hexagon.Block033.half0552, HalfGeometryData.Hexagon.Block033.half0552Plan⟩ ⟨GramData.Hexagon.Block033.half0553, GramData.Hexagon.Block033.half0553Geometry, HalfGeometryData.Hexagon.Block033.half0553, HalfGeometryData.Hexagon.Block033.half0553Plan⟩⟩, -- case0368
  ⟨184, 2, .bounds ⟨GramData.Hexagon.Block033.half0552, GramData.Hexagon.Block033.half0552Geometry, HalfGeometryData.Hexagon.Block033.half0552, HalfGeometryData.Hexagon.Block033.half0552Plan⟩ ⟨GramData.Hexagon.Block033.half0554, GramData.Hexagon.Block033.half0554Geometry, HalfGeometryData.Hexagon.Block033.half0554, HalfGeometryData.Hexagon.Block033.half0554Plan⟩⟩, -- case0369
  ⟨185, 1, .bounds ⟨GramData.Hexagon.Block033.half0555, GramData.Hexagon.Block033.half0555Geometry, HalfGeometryData.Hexagon.Block033.half0555, HalfGeometryData.Hexagon.Block033.half0555Plan⟩ ⟨GramData.Hexagon.Block033.half0556, GramData.Hexagon.Block033.half0556Geometry, HalfGeometryData.Hexagon.Block033.half0556, HalfGeometryData.Hexagon.Block033.half0556Plan⟩⟩, -- case0370
  ⟨185, 2, .bounds ⟨GramData.Hexagon.Block033.half0555, GramData.Hexagon.Block033.half0555Geometry, HalfGeometryData.Hexagon.Block033.half0555, HalfGeometryData.Hexagon.Block033.half0555Plan⟩ ⟨GramData.Hexagon.Block033.half0557, GramData.Hexagon.Block033.half0557Geometry, HalfGeometryData.Hexagon.Block033.half0557, HalfGeometryData.Hexagon.Block033.half0557Plan⟩⟩, -- case0371
  ⟨186, 1, .bounds ⟨GramData.Hexagon.Block033.half0558, GramData.Hexagon.Block033.half0558Geometry, HalfGeometryData.Hexagon.Block033.half0558, HalfGeometryData.Hexagon.Block033.half0558Plan⟩ ⟨GramData.Hexagon.Block033.half0559, GramData.Hexagon.Block033.half0559Geometry, HalfGeometryData.Hexagon.Block033.half0559, HalfGeometryData.Hexagon.Block033.half0559Plan⟩⟩, -- case0372
  ⟨186, 2, .bounds ⟨GramData.Hexagon.Block033.half0558, GramData.Hexagon.Block033.half0558Geometry, HalfGeometryData.Hexagon.Block033.half0558, HalfGeometryData.Hexagon.Block033.half0558Plan⟩ ⟨GramData.Hexagon.Block033.half0560, GramData.Hexagon.Block033.half0560Geometry, HalfGeometryData.Hexagon.Block033.half0560, HalfGeometryData.Hexagon.Block033.half0560Plan⟩⟩, -- case0373
  ⟨187, 1, .bounds ⟨GramData.Hexagon.Block033.half0561, GramData.Hexagon.Block033.half0561Geometry, HalfGeometryData.Hexagon.Block033.half0561, HalfGeometryData.Hexagon.Block033.half0561Plan⟩ ⟨GramData.Hexagon.Block033.half0562, GramData.Hexagon.Block033.half0562Geometry, HalfGeometryData.Hexagon.Block033.half0562, HalfGeometryData.Hexagon.Block033.half0562Plan⟩⟩, -- case0374
  ⟨187, 2, .bounds ⟨GramData.Hexagon.Block033.half0561, GramData.Hexagon.Block033.half0561Geometry, HalfGeometryData.Hexagon.Block033.half0561, HalfGeometryData.Hexagon.Block033.half0561Plan⟩ ⟨GramData.Hexagon.Block033.half0563, GramData.Hexagon.Block033.half0563Geometry, HalfGeometryData.Hexagon.Block033.half0563, HalfGeometryData.Hexagon.Block033.half0563Plan⟩⟩, -- case0375
  ⟨188, 1, .bounds ⟨GramData.Hexagon.Block033.half0564, GramData.Hexagon.Block033.half0564Geometry, HalfGeometryData.Hexagon.Block033.half0564, HalfGeometryData.Hexagon.Block033.half0564Plan⟩ ⟨GramData.Hexagon.Block033.half0565, GramData.Hexagon.Block033.half0565Geometry, HalfGeometryData.Hexagon.Block033.half0565, HalfGeometryData.Hexagon.Block033.half0565Plan⟩⟩, -- case0376
  ⟨188, 2, .bounds ⟨GramData.Hexagon.Block033.half0564, GramData.Hexagon.Block033.half0564Geometry, HalfGeometryData.Hexagon.Block033.half0564, HalfGeometryData.Hexagon.Block033.half0564Plan⟩ ⟨GramData.Hexagon.Block033.half0566, GramData.Hexagon.Block033.half0566Geometry, HalfGeometryData.Hexagon.Block033.half0566, HalfGeometryData.Hexagon.Block033.half0566Plan⟩⟩, -- case0377
  ⟨189, 1, .bounds ⟨GramData.Hexagon.Block033.half0567, GramData.Hexagon.Block033.half0567Geometry, HalfGeometryData.Hexagon.Block033.half0567, HalfGeometryData.Hexagon.Block033.half0567Plan⟩ ⟨GramData.Hexagon.Block034.half0568, GramData.Hexagon.Block034.half0568Geometry, HalfGeometryData.Hexagon.Block034.half0568, HalfGeometryData.Hexagon.Block034.half0568Plan⟩⟩, -- case0378
  ⟨189, 2, .bounds ⟨GramData.Hexagon.Block033.half0567, GramData.Hexagon.Block033.half0567Geometry, HalfGeometryData.Hexagon.Block033.half0567, HalfGeometryData.Hexagon.Block033.half0567Plan⟩ ⟨GramData.Hexagon.Block034.half0569, GramData.Hexagon.Block034.half0569Geometry, HalfGeometryData.Hexagon.Block034.half0569, HalfGeometryData.Hexagon.Block034.half0569Plan⟩⟩, -- case0379
  ⟨190, 1, .bounds ⟨GramData.Hexagon.Block034.half0570, GramData.Hexagon.Block034.half0570Geometry, HalfGeometryData.Hexagon.Block034.half0570, HalfGeometryData.Hexagon.Block034.half0570Plan⟩ ⟨GramData.Hexagon.Block034.half0571, GramData.Hexagon.Block034.half0571Geometry, HalfGeometryData.Hexagon.Block034.half0571, HalfGeometryData.Hexagon.Block034.half0571Plan⟩⟩, -- case0380
  ⟨190, 2, .bounds ⟨GramData.Hexagon.Block034.half0570, GramData.Hexagon.Block034.half0570Geometry, HalfGeometryData.Hexagon.Block034.half0570, HalfGeometryData.Hexagon.Block034.half0570Plan⟩ ⟨GramData.Hexagon.Block034.half0572, GramData.Hexagon.Block034.half0572Geometry, HalfGeometryData.Hexagon.Block034.half0572, HalfGeometryData.Hexagon.Block034.half0572Plan⟩⟩, -- case0381
  ⟨191, 1, .bounds ⟨GramData.Hexagon.Block034.half0573, GramData.Hexagon.Block034.half0573Geometry, HalfGeometryData.Hexagon.Block034.half0573, HalfGeometryData.Hexagon.Block034.half0573Plan⟩ ⟨GramData.Hexagon.Block034.half0574, GramData.Hexagon.Block034.half0574Geometry, HalfGeometryData.Hexagon.Block034.half0574, HalfGeometryData.Hexagon.Block034.half0574Plan⟩⟩, -- case0382
  ⟨191, 2, .bounds ⟨GramData.Hexagon.Block034.half0573, GramData.Hexagon.Block034.half0573Geometry, HalfGeometryData.Hexagon.Block034.half0573, HalfGeometryData.Hexagon.Block034.half0573Plan⟩ ⟨GramData.Hexagon.Block034.half0575, GramData.Hexagon.Block034.half0575Geometry, HalfGeometryData.Hexagon.Block034.half0575, HalfGeometryData.Hexagon.Block034.half0575Plan⟩⟩ -- case0383
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block033.half0552_check, GramData.Hexagon.Block033.half0552_role_check,
    HalfGeometryData.Hexagon.Block033.half0552_check, HalfGeometryData.Hexagon.Block033.half0552_plan_check,
    GramData.Hexagon.Block033.half0553_check, GramData.Hexagon.Block033.half0553_role_check,
    HalfGeometryData.Hexagon.Block033.half0553_check, HalfGeometryData.Hexagon.Block033.half0553_plan_check,
    GramData.Hexagon.Block033.half0554_check, GramData.Hexagon.Block033.half0554_role_check,
    HalfGeometryData.Hexagon.Block033.half0554_check, HalfGeometryData.Hexagon.Block033.half0554_plan_check,
    GramData.Hexagon.Block033.half0555_check, GramData.Hexagon.Block033.half0555_role_check,
    HalfGeometryData.Hexagon.Block033.half0555_check, HalfGeometryData.Hexagon.Block033.half0555_plan_check,
    GramData.Hexagon.Block033.half0556_check, GramData.Hexagon.Block033.half0556_role_check,
    HalfGeometryData.Hexagon.Block033.half0556_check, HalfGeometryData.Hexagon.Block033.half0556_plan_check,
    GramData.Hexagon.Block033.half0557_check, GramData.Hexagon.Block033.half0557_role_check,
    HalfGeometryData.Hexagon.Block033.half0557_check, HalfGeometryData.Hexagon.Block033.half0557_plan_check,
    GramData.Hexagon.Block033.half0558_check, GramData.Hexagon.Block033.half0558_role_check,
    HalfGeometryData.Hexagon.Block033.half0558_check, HalfGeometryData.Hexagon.Block033.half0558_plan_check,
    GramData.Hexagon.Block033.half0559_check, GramData.Hexagon.Block033.half0559_role_check,
    HalfGeometryData.Hexagon.Block033.half0559_check, HalfGeometryData.Hexagon.Block033.half0559_plan_check,
    GramData.Hexagon.Block033.half0560_check, GramData.Hexagon.Block033.half0560_role_check,
    HalfGeometryData.Hexagon.Block033.half0560_check, HalfGeometryData.Hexagon.Block033.half0560_plan_check,
    GramData.Hexagon.Block033.half0561_check, GramData.Hexagon.Block033.half0561_role_check,
    HalfGeometryData.Hexagon.Block033.half0561_check, HalfGeometryData.Hexagon.Block033.half0561_plan_check,
    GramData.Hexagon.Block033.half0562_check, GramData.Hexagon.Block033.half0562_role_check,
    HalfGeometryData.Hexagon.Block033.half0562_check, HalfGeometryData.Hexagon.Block033.half0562_plan_check,
    GramData.Hexagon.Block033.half0563_check, GramData.Hexagon.Block033.half0563_role_check,
    HalfGeometryData.Hexagon.Block033.half0563_check, HalfGeometryData.Hexagon.Block033.half0563_plan_check,
    GramData.Hexagon.Block033.half0564_check, GramData.Hexagon.Block033.half0564_role_check,
    HalfGeometryData.Hexagon.Block033.half0564_check, HalfGeometryData.Hexagon.Block033.half0564_plan_check,
    GramData.Hexagon.Block033.half0565_check, GramData.Hexagon.Block033.half0565_role_check,
    HalfGeometryData.Hexagon.Block033.half0565_check, HalfGeometryData.Hexagon.Block033.half0565_plan_check,
    GramData.Hexagon.Block033.half0566_check, GramData.Hexagon.Block033.half0566_role_check,
    HalfGeometryData.Hexagon.Block033.half0566_check, HalfGeometryData.Hexagon.Block033.half0566_plan_check,
    GramData.Hexagon.Block033.half0567_check, GramData.Hexagon.Block033.half0567_role_check,
    HalfGeometryData.Hexagon.Block033.half0567_check, HalfGeometryData.Hexagon.Block033.half0567_plan_check,
    GramData.Hexagon.Block034.half0568_check, GramData.Hexagon.Block034.half0568_role_check,
    HalfGeometryData.Hexagon.Block034.half0568_check, HalfGeometryData.Hexagon.Block034.half0568_plan_check,
    GramData.Hexagon.Block034.half0569_check, GramData.Hexagon.Block034.half0569_role_check,
    HalfGeometryData.Hexagon.Block034.half0569_check, HalfGeometryData.Hexagon.Block034.half0569_plan_check,
    GramData.Hexagon.Block034.half0570_check, GramData.Hexagon.Block034.half0570_role_check,
    HalfGeometryData.Hexagon.Block034.half0570_check, HalfGeometryData.Hexagon.Block034.half0570_plan_check,
    GramData.Hexagon.Block034.half0571_check, GramData.Hexagon.Block034.half0571_role_check,
    HalfGeometryData.Hexagon.Block034.half0571_check, HalfGeometryData.Hexagon.Block034.half0571_plan_check,
    GramData.Hexagon.Block034.half0572_check, GramData.Hexagon.Block034.half0572_role_check,
    HalfGeometryData.Hexagon.Block034.half0572_check, HalfGeometryData.Hexagon.Block034.half0572_plan_check,
    GramData.Hexagon.Block034.half0573_check, GramData.Hexagon.Block034.half0573_role_check,
    HalfGeometryData.Hexagon.Block034.half0573_check, HalfGeometryData.Hexagon.Block034.half0573_plan_check,
    GramData.Hexagon.Block034.half0574_check, GramData.Hexagon.Block034.half0574_role_check,
    HalfGeometryData.Hexagon.Block034.half0574_check, HalfGeometryData.Hexagon.Block034.half0574_plan_check,
    GramData.Hexagon.Block034.half0575_check, GramData.Hexagon.Block034.half0575_role_check,
    HalfGeometryData.Hexagon.Block034.half0575_check, HalfGeometryData.Hexagon.Block034.half0575_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block023
