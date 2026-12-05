module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block033
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block034
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block023
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨184, 1, .bounds ⟨GramData.Block033.half0552, GramData.Block033.half0552Geometry, HalfGeometryData.Block033.half0552, HalfGeometryData.Block033.half0552Plan⟩ ⟨GramData.Block033.half0553, GramData.Block033.half0553Geometry, HalfGeometryData.Block033.half0553, HalfGeometryData.Block033.half0553Plan⟩⟩, -- case0368
  ⟨184, 2, .bounds ⟨GramData.Block033.half0552, GramData.Block033.half0552Geometry, HalfGeometryData.Block033.half0552, HalfGeometryData.Block033.half0552Plan⟩ ⟨GramData.Block033.half0554, GramData.Block033.half0554Geometry, HalfGeometryData.Block033.half0554, HalfGeometryData.Block033.half0554Plan⟩⟩, -- case0369
  ⟨185, 1, .bounds ⟨GramData.Block033.half0555, GramData.Block033.half0555Geometry, HalfGeometryData.Block033.half0555, HalfGeometryData.Block033.half0555Plan⟩ ⟨GramData.Block033.half0556, GramData.Block033.half0556Geometry, HalfGeometryData.Block033.half0556, HalfGeometryData.Block033.half0556Plan⟩⟩, -- case0370
  ⟨185, 2, .bounds ⟨GramData.Block033.half0555, GramData.Block033.half0555Geometry, HalfGeometryData.Block033.half0555, HalfGeometryData.Block033.half0555Plan⟩ ⟨GramData.Block033.half0557, GramData.Block033.half0557Geometry, HalfGeometryData.Block033.half0557, HalfGeometryData.Block033.half0557Plan⟩⟩, -- case0371
  ⟨186, 1, .bounds ⟨GramData.Block033.half0558, GramData.Block033.half0558Geometry, HalfGeometryData.Block033.half0558, HalfGeometryData.Block033.half0558Plan⟩ ⟨GramData.Block033.half0559, GramData.Block033.half0559Geometry, HalfGeometryData.Block033.half0559, HalfGeometryData.Block033.half0559Plan⟩⟩, -- case0372
  ⟨186, 2, .bounds ⟨GramData.Block033.half0558, GramData.Block033.half0558Geometry, HalfGeometryData.Block033.half0558, HalfGeometryData.Block033.half0558Plan⟩ ⟨GramData.Block033.half0560, GramData.Block033.half0560Geometry, HalfGeometryData.Block033.half0560, HalfGeometryData.Block033.half0560Plan⟩⟩, -- case0373
  ⟨187, 1, .bounds ⟨GramData.Block033.half0561, GramData.Block033.half0561Geometry, HalfGeometryData.Block033.half0561, HalfGeometryData.Block033.half0561Plan⟩ ⟨GramData.Block033.half0562, GramData.Block033.half0562Geometry, HalfGeometryData.Block033.half0562, HalfGeometryData.Block033.half0562Plan⟩⟩, -- case0374
  ⟨187, 2, .bounds ⟨GramData.Block033.half0561, GramData.Block033.half0561Geometry, HalfGeometryData.Block033.half0561, HalfGeometryData.Block033.half0561Plan⟩ ⟨GramData.Block033.half0563, GramData.Block033.half0563Geometry, HalfGeometryData.Block033.half0563, HalfGeometryData.Block033.half0563Plan⟩⟩, -- case0375
  ⟨188, 1, .bounds ⟨GramData.Block033.half0564, GramData.Block033.half0564Geometry, HalfGeometryData.Block033.half0564, HalfGeometryData.Block033.half0564Plan⟩ ⟨GramData.Block033.half0565, GramData.Block033.half0565Geometry, HalfGeometryData.Block033.half0565, HalfGeometryData.Block033.half0565Plan⟩⟩, -- case0376
  ⟨188, 2, .bounds ⟨GramData.Block033.half0564, GramData.Block033.half0564Geometry, HalfGeometryData.Block033.half0564, HalfGeometryData.Block033.half0564Plan⟩ ⟨GramData.Block033.half0566, GramData.Block033.half0566Geometry, HalfGeometryData.Block033.half0566, HalfGeometryData.Block033.half0566Plan⟩⟩, -- case0377
  ⟨189, 1, .bounds ⟨GramData.Block033.half0567, GramData.Block033.half0567Geometry, HalfGeometryData.Block033.half0567, HalfGeometryData.Block033.half0567Plan⟩ ⟨GramData.Block034.half0568, GramData.Block034.half0568Geometry, HalfGeometryData.Block034.half0568, HalfGeometryData.Block034.half0568Plan⟩⟩, -- case0378
  ⟨189, 2, .bounds ⟨GramData.Block033.half0567, GramData.Block033.half0567Geometry, HalfGeometryData.Block033.half0567, HalfGeometryData.Block033.half0567Plan⟩ ⟨GramData.Block034.half0569, GramData.Block034.half0569Geometry, HalfGeometryData.Block034.half0569, HalfGeometryData.Block034.half0569Plan⟩⟩, -- case0379
  ⟨190, 1, .bounds ⟨GramData.Block034.half0570, GramData.Block034.half0570Geometry, HalfGeometryData.Block034.half0570, HalfGeometryData.Block034.half0570Plan⟩ ⟨GramData.Block034.half0571, GramData.Block034.half0571Geometry, HalfGeometryData.Block034.half0571, HalfGeometryData.Block034.half0571Plan⟩⟩, -- case0380
  ⟨190, 2, .bounds ⟨GramData.Block034.half0570, GramData.Block034.half0570Geometry, HalfGeometryData.Block034.half0570, HalfGeometryData.Block034.half0570Plan⟩ ⟨GramData.Block034.half0572, GramData.Block034.half0572Geometry, HalfGeometryData.Block034.half0572, HalfGeometryData.Block034.half0572Plan⟩⟩, -- case0381
  ⟨191, 1, .bounds ⟨GramData.Block034.half0573, GramData.Block034.half0573Geometry, HalfGeometryData.Block034.half0573, HalfGeometryData.Block034.half0573Plan⟩ ⟨GramData.Block034.half0574, GramData.Block034.half0574Geometry, HalfGeometryData.Block034.half0574, HalfGeometryData.Block034.half0574Plan⟩⟩, -- case0382
  ⟨191, 2, .bounds ⟨GramData.Block034.half0573, GramData.Block034.half0573Geometry, HalfGeometryData.Block034.half0573, HalfGeometryData.Block034.half0573Plan⟩ ⟨GramData.Block034.half0575, GramData.Block034.half0575Geometry, HalfGeometryData.Block034.half0575, HalfGeometryData.Block034.half0575Plan⟩⟩ -- case0383
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block033.half0552_check, GramData.Block033.half0552_role_check,
    HalfGeometryData.Block033.half0552_check, HalfGeometryData.Block033.half0552_plan_check,
    GramData.Block033.half0553_check, GramData.Block033.half0553_role_check,
    HalfGeometryData.Block033.half0553_check, HalfGeometryData.Block033.half0553_plan_check,
    GramData.Block033.half0554_check, GramData.Block033.half0554_role_check,
    HalfGeometryData.Block033.half0554_check, HalfGeometryData.Block033.half0554_plan_check,
    GramData.Block033.half0555_check, GramData.Block033.half0555_role_check,
    HalfGeometryData.Block033.half0555_check, HalfGeometryData.Block033.half0555_plan_check,
    GramData.Block033.half0556_check, GramData.Block033.half0556_role_check,
    HalfGeometryData.Block033.half0556_check, HalfGeometryData.Block033.half0556_plan_check,
    GramData.Block033.half0557_check, GramData.Block033.half0557_role_check,
    HalfGeometryData.Block033.half0557_check, HalfGeometryData.Block033.half0557_plan_check,
    GramData.Block033.half0558_check, GramData.Block033.half0558_role_check,
    HalfGeometryData.Block033.half0558_check, HalfGeometryData.Block033.half0558_plan_check,
    GramData.Block033.half0559_check, GramData.Block033.half0559_role_check,
    HalfGeometryData.Block033.half0559_check, HalfGeometryData.Block033.half0559_plan_check,
    GramData.Block033.half0560_check, GramData.Block033.half0560_role_check,
    HalfGeometryData.Block033.half0560_check, HalfGeometryData.Block033.half0560_plan_check,
    GramData.Block033.half0561_check, GramData.Block033.half0561_role_check,
    HalfGeometryData.Block033.half0561_check, HalfGeometryData.Block033.half0561_plan_check,
    GramData.Block033.half0562_check, GramData.Block033.half0562_role_check,
    HalfGeometryData.Block033.half0562_check, HalfGeometryData.Block033.half0562_plan_check,
    GramData.Block033.half0563_check, GramData.Block033.half0563_role_check,
    HalfGeometryData.Block033.half0563_check, HalfGeometryData.Block033.half0563_plan_check,
    GramData.Block033.half0564_check, GramData.Block033.half0564_role_check,
    HalfGeometryData.Block033.half0564_check, HalfGeometryData.Block033.half0564_plan_check,
    GramData.Block033.half0565_check, GramData.Block033.half0565_role_check,
    HalfGeometryData.Block033.half0565_check, HalfGeometryData.Block033.half0565_plan_check,
    GramData.Block033.half0566_check, GramData.Block033.half0566_role_check,
    HalfGeometryData.Block033.half0566_check, HalfGeometryData.Block033.half0566_plan_check,
    GramData.Block033.half0567_check, GramData.Block033.half0567_role_check,
    HalfGeometryData.Block033.half0567_check, HalfGeometryData.Block033.half0567_plan_check,
    GramData.Block034.half0568_check, GramData.Block034.half0568_role_check,
    HalfGeometryData.Block034.half0568_check, HalfGeometryData.Block034.half0568_plan_check,
    GramData.Block034.half0569_check, GramData.Block034.half0569_role_check,
    HalfGeometryData.Block034.half0569_check, HalfGeometryData.Block034.half0569_plan_check,
    GramData.Block034.half0570_check, GramData.Block034.half0570_role_check,
    HalfGeometryData.Block034.half0570_check, HalfGeometryData.Block034.half0570_plan_check,
    GramData.Block034.half0571_check, GramData.Block034.half0571_role_check,
    HalfGeometryData.Block034.half0571_check, HalfGeometryData.Block034.half0571_plan_check,
    GramData.Block034.half0572_check, GramData.Block034.half0572_role_check,
    HalfGeometryData.Block034.half0572_check, HalfGeometryData.Block034.half0572_plan_check,
    GramData.Block034.half0573_check, GramData.Block034.half0573_role_check,
    HalfGeometryData.Block034.half0573_check, HalfGeometryData.Block034.half0573_plan_check,
    GramData.Block034.half0574_check, GramData.Block034.half0574_role_check,
    HalfGeometryData.Block034.half0574_check, HalfGeometryData.Block034.half0574_plan_check,
    GramData.Block034.half0575_check, GramData.Block034.half0575_role_check,
    HalfGeometryData.Block034.half0575_check, HalfGeometryData.Block034.half0575_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block023
