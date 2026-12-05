module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block034
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block035
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block024
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨192, 1, .bounds ⟨GramData.Block034.half0576, GramData.Block034.half0576Geometry, HalfGeometryData.Block034.half0576, HalfGeometryData.Block034.half0576Plan⟩ ⟨GramData.Block034.half0577, GramData.Block034.half0577Geometry, HalfGeometryData.Block034.half0577, HalfGeometryData.Block034.half0577Plan⟩⟩, -- case0384
  ⟨192, 2, .bounds ⟨GramData.Block034.half0576, GramData.Block034.half0576Geometry, HalfGeometryData.Block034.half0576, HalfGeometryData.Block034.half0576Plan⟩ ⟨GramData.Block034.half0578, GramData.Block034.half0578Geometry, HalfGeometryData.Block034.half0578, HalfGeometryData.Block034.half0578Plan⟩⟩, -- case0385
  ⟨193, 1, .bounds ⟨GramData.Block034.half0579, GramData.Block034.half0579Geometry, HalfGeometryData.Block034.half0579, HalfGeometryData.Block034.half0579Plan⟩ ⟨GramData.Block034.half0580, GramData.Block034.half0580Geometry, HalfGeometryData.Block034.half0580, HalfGeometryData.Block034.half0580Plan⟩⟩, -- case0386
  ⟨193, 2, .bounds ⟨GramData.Block034.half0579, GramData.Block034.half0579Geometry, HalfGeometryData.Block034.half0579, HalfGeometryData.Block034.half0579Plan⟩ ⟨GramData.Block034.half0581, GramData.Block034.half0581Geometry, HalfGeometryData.Block034.half0581, HalfGeometryData.Block034.half0581Plan⟩⟩, -- case0387
  ⟨194, 1, .bounds ⟨GramData.Block034.half0582, GramData.Block034.half0582Geometry, HalfGeometryData.Block034.half0582, HalfGeometryData.Block034.half0582Plan⟩ ⟨GramData.Block034.half0583, GramData.Block034.half0583Geometry, HalfGeometryData.Block034.half0583, HalfGeometryData.Block034.half0583Plan⟩⟩, -- case0388
  ⟨194, 2, .bounds ⟨GramData.Block034.half0582, GramData.Block034.half0582Geometry, HalfGeometryData.Block034.half0582, HalfGeometryData.Block034.half0582Plan⟩ ⟨GramData.Block035.half0584, GramData.Block035.half0584Geometry, HalfGeometryData.Block035.half0584, HalfGeometryData.Block035.half0584Plan⟩⟩, -- case0389
  ⟨195, 1, .bounds ⟨GramData.Block035.half0585, GramData.Block035.half0585Geometry, HalfGeometryData.Block035.half0585, HalfGeometryData.Block035.half0585Plan⟩ ⟨GramData.Block035.half0586, GramData.Block035.half0586Geometry, HalfGeometryData.Block035.half0586, HalfGeometryData.Block035.half0586Plan⟩⟩, -- case0390
  ⟨195, 2, .bounds ⟨GramData.Block035.half0585, GramData.Block035.half0585Geometry, HalfGeometryData.Block035.half0585, HalfGeometryData.Block035.half0585Plan⟩ ⟨GramData.Block035.half0587, GramData.Block035.half0587Geometry, HalfGeometryData.Block035.half0587, HalfGeometryData.Block035.half0587Plan⟩⟩, -- case0391
  ⟨196, 1, .bounds ⟨GramData.Block035.half0588, GramData.Block035.half0588Geometry, HalfGeometryData.Block035.half0588, HalfGeometryData.Block035.half0588Plan⟩ ⟨GramData.Block035.half0589, GramData.Block035.half0589Geometry, HalfGeometryData.Block035.half0589, HalfGeometryData.Block035.half0589Plan⟩⟩, -- case0392
  ⟨196, 2, .bounds ⟨GramData.Block035.half0588, GramData.Block035.half0588Geometry, HalfGeometryData.Block035.half0588, HalfGeometryData.Block035.half0588Plan⟩ ⟨GramData.Block035.half0590, GramData.Block035.half0590Geometry, HalfGeometryData.Block035.half0590, HalfGeometryData.Block035.half0590Plan⟩⟩, -- case0393
  ⟨197, 1, .bounds ⟨GramData.Block035.half0591, GramData.Block035.half0591Geometry, HalfGeometryData.Block035.half0591, HalfGeometryData.Block035.half0591Plan⟩ ⟨GramData.Block035.half0592, GramData.Block035.half0592Geometry, HalfGeometryData.Block035.half0592, HalfGeometryData.Block035.half0592Plan⟩⟩, -- case0394
  ⟨197, 2, .bounds ⟨GramData.Block035.half0591, GramData.Block035.half0591Geometry, HalfGeometryData.Block035.half0591, HalfGeometryData.Block035.half0591Plan⟩ ⟨GramData.Block035.half0593, GramData.Block035.half0593Geometry, HalfGeometryData.Block035.half0593, HalfGeometryData.Block035.half0593Plan⟩⟩, -- case0395
  ⟨198, 1, .bounds ⟨GramData.Block035.half0594, GramData.Block035.half0594Geometry, HalfGeometryData.Block035.half0594, HalfGeometryData.Block035.half0594Plan⟩ ⟨GramData.Block035.half0595, GramData.Block035.half0595Geometry, HalfGeometryData.Block035.half0595, HalfGeometryData.Block035.half0595Plan⟩⟩, -- case0396
  ⟨198, 2, .bounds ⟨GramData.Block035.half0594, GramData.Block035.half0594Geometry, HalfGeometryData.Block035.half0594, HalfGeometryData.Block035.half0594Plan⟩ ⟨GramData.Block035.half0596, GramData.Block035.half0596Geometry, HalfGeometryData.Block035.half0596, HalfGeometryData.Block035.half0596Plan⟩⟩, -- case0397
  ⟨199, 1, .bounds ⟨GramData.Block035.half0597, GramData.Block035.half0597Geometry, HalfGeometryData.Block035.half0597, HalfGeometryData.Block035.half0597Plan⟩ ⟨GramData.Block035.half0598, GramData.Block035.half0598Geometry, HalfGeometryData.Block035.half0598, HalfGeometryData.Block035.half0598Plan⟩⟩, -- case0398
  ⟨199, 2, .bounds ⟨GramData.Block035.half0597, GramData.Block035.half0597Geometry, HalfGeometryData.Block035.half0597, HalfGeometryData.Block035.half0597Plan⟩ ⟨GramData.Block035.half0599, GramData.Block035.half0599Geometry, HalfGeometryData.Block035.half0599, HalfGeometryData.Block035.half0599Plan⟩⟩ -- case0399
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block034.half0576_check, GramData.Block034.half0576_role_check,
    HalfGeometryData.Block034.half0576_check, HalfGeometryData.Block034.half0576_plan_check,
    GramData.Block034.half0577_check, GramData.Block034.half0577_role_check,
    HalfGeometryData.Block034.half0577_check, HalfGeometryData.Block034.half0577_plan_check,
    GramData.Block034.half0578_check, GramData.Block034.half0578_role_check,
    HalfGeometryData.Block034.half0578_check, HalfGeometryData.Block034.half0578_plan_check,
    GramData.Block034.half0579_check, GramData.Block034.half0579_role_check,
    HalfGeometryData.Block034.half0579_check, HalfGeometryData.Block034.half0579_plan_check,
    GramData.Block034.half0580_check, GramData.Block034.half0580_role_check,
    HalfGeometryData.Block034.half0580_check, HalfGeometryData.Block034.half0580_plan_check,
    GramData.Block034.half0581_check, GramData.Block034.half0581_role_check,
    HalfGeometryData.Block034.half0581_check, HalfGeometryData.Block034.half0581_plan_check,
    GramData.Block034.half0582_check, GramData.Block034.half0582_role_check,
    HalfGeometryData.Block034.half0582_check, HalfGeometryData.Block034.half0582_plan_check,
    GramData.Block034.half0583_check, GramData.Block034.half0583_role_check,
    HalfGeometryData.Block034.half0583_check, HalfGeometryData.Block034.half0583_plan_check,
    GramData.Block035.half0584_check, GramData.Block035.half0584_role_check,
    HalfGeometryData.Block035.half0584_check, HalfGeometryData.Block035.half0584_plan_check,
    GramData.Block035.half0585_check, GramData.Block035.half0585_role_check,
    HalfGeometryData.Block035.half0585_check, HalfGeometryData.Block035.half0585_plan_check,
    GramData.Block035.half0586_check, GramData.Block035.half0586_role_check,
    HalfGeometryData.Block035.half0586_check, HalfGeometryData.Block035.half0586_plan_check,
    GramData.Block035.half0587_check, GramData.Block035.half0587_role_check,
    HalfGeometryData.Block035.half0587_check, HalfGeometryData.Block035.half0587_plan_check,
    GramData.Block035.half0588_check, GramData.Block035.half0588_role_check,
    HalfGeometryData.Block035.half0588_check, HalfGeometryData.Block035.half0588_plan_check,
    GramData.Block035.half0589_check, GramData.Block035.half0589_role_check,
    HalfGeometryData.Block035.half0589_check, HalfGeometryData.Block035.half0589_plan_check,
    GramData.Block035.half0590_check, GramData.Block035.half0590_role_check,
    HalfGeometryData.Block035.half0590_check, HalfGeometryData.Block035.half0590_plan_check,
    GramData.Block035.half0591_check, GramData.Block035.half0591_role_check,
    HalfGeometryData.Block035.half0591_check, HalfGeometryData.Block035.half0591_plan_check,
    GramData.Block035.half0592_check, GramData.Block035.half0592_role_check,
    HalfGeometryData.Block035.half0592_check, HalfGeometryData.Block035.half0592_plan_check,
    GramData.Block035.half0593_check, GramData.Block035.half0593_role_check,
    HalfGeometryData.Block035.half0593_check, HalfGeometryData.Block035.half0593_plan_check,
    GramData.Block035.half0594_check, GramData.Block035.half0594_role_check,
    HalfGeometryData.Block035.half0594_check, HalfGeometryData.Block035.half0594_plan_check,
    GramData.Block035.half0595_check, GramData.Block035.half0595_role_check,
    HalfGeometryData.Block035.half0595_check, HalfGeometryData.Block035.half0595_plan_check,
    GramData.Block035.half0596_check, GramData.Block035.half0596_role_check,
    HalfGeometryData.Block035.half0596_check, HalfGeometryData.Block035.half0596_plan_check,
    GramData.Block035.half0597_check, GramData.Block035.half0597_role_check,
    HalfGeometryData.Block035.half0597_check, HalfGeometryData.Block035.half0597_plan_check,
    GramData.Block035.half0598_check, GramData.Block035.half0598_role_check,
    HalfGeometryData.Block035.half0598_check, HalfGeometryData.Block035.half0598_plan_check,
    GramData.Block035.half0599_check, GramData.Block035.half0599_role_check,
    HalfGeometryData.Block035.half0599_check, HalfGeometryData.Block035.half0599_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block024
