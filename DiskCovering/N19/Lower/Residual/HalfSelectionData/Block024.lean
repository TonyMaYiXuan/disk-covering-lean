module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block034
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block035
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block024
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨192, 1, .bounds ⟨GramData.Hexagon.Block034.half0576, GramData.Hexagon.Block034.half0576Geometry, HalfGeometryData.Hexagon.Block034.half0576, HalfGeometryData.Hexagon.Block034.half0576Plan⟩ ⟨GramData.Hexagon.Block034.half0577, GramData.Hexagon.Block034.half0577Geometry, HalfGeometryData.Hexagon.Block034.half0577, HalfGeometryData.Hexagon.Block034.half0577Plan⟩⟩, -- case0384
  ⟨192, 2, .bounds ⟨GramData.Hexagon.Block034.half0576, GramData.Hexagon.Block034.half0576Geometry, HalfGeometryData.Hexagon.Block034.half0576, HalfGeometryData.Hexagon.Block034.half0576Plan⟩ ⟨GramData.Hexagon.Block034.half0578, GramData.Hexagon.Block034.half0578Geometry, HalfGeometryData.Hexagon.Block034.half0578, HalfGeometryData.Hexagon.Block034.half0578Plan⟩⟩, -- case0385
  ⟨193, 1, .bounds ⟨GramData.Hexagon.Block034.half0579, GramData.Hexagon.Block034.half0579Geometry, HalfGeometryData.Hexagon.Block034.half0579, HalfGeometryData.Hexagon.Block034.half0579Plan⟩ ⟨GramData.Hexagon.Block034.half0580, GramData.Hexagon.Block034.half0580Geometry, HalfGeometryData.Hexagon.Block034.half0580, HalfGeometryData.Hexagon.Block034.half0580Plan⟩⟩, -- case0386
  ⟨193, 2, .bounds ⟨GramData.Hexagon.Block034.half0579, GramData.Hexagon.Block034.half0579Geometry, HalfGeometryData.Hexagon.Block034.half0579, HalfGeometryData.Hexagon.Block034.half0579Plan⟩ ⟨GramData.Hexagon.Block034.half0581, GramData.Hexagon.Block034.half0581Geometry, HalfGeometryData.Hexagon.Block034.half0581, HalfGeometryData.Hexagon.Block034.half0581Plan⟩⟩, -- case0387
  ⟨194, 1, .bounds ⟨GramData.Hexagon.Block034.half0582, GramData.Hexagon.Block034.half0582Geometry, HalfGeometryData.Hexagon.Block034.half0582, HalfGeometryData.Hexagon.Block034.half0582Plan⟩ ⟨GramData.Hexagon.Block034.half0583, GramData.Hexagon.Block034.half0583Geometry, HalfGeometryData.Hexagon.Block034.half0583, HalfGeometryData.Hexagon.Block034.half0583Plan⟩⟩, -- case0388
  ⟨194, 2, .bounds ⟨GramData.Hexagon.Block034.half0582, GramData.Hexagon.Block034.half0582Geometry, HalfGeometryData.Hexagon.Block034.half0582, HalfGeometryData.Hexagon.Block034.half0582Plan⟩ ⟨GramData.Hexagon.Block035.half0584, GramData.Hexagon.Block035.half0584Geometry, HalfGeometryData.Hexagon.Block035.half0584, HalfGeometryData.Hexagon.Block035.half0584Plan⟩⟩, -- case0389
  ⟨195, 1, .bounds ⟨GramData.Hexagon.Block035.half0585, GramData.Hexagon.Block035.half0585Geometry, HalfGeometryData.Hexagon.Block035.half0585, HalfGeometryData.Hexagon.Block035.half0585Plan⟩ ⟨GramData.Hexagon.Block035.half0586, GramData.Hexagon.Block035.half0586Geometry, HalfGeometryData.Hexagon.Block035.half0586, HalfGeometryData.Hexagon.Block035.half0586Plan⟩⟩, -- case0390
  ⟨195, 2, .bounds ⟨GramData.Hexagon.Block035.half0585, GramData.Hexagon.Block035.half0585Geometry, HalfGeometryData.Hexagon.Block035.half0585, HalfGeometryData.Hexagon.Block035.half0585Plan⟩ ⟨GramData.Hexagon.Block035.half0587, GramData.Hexagon.Block035.half0587Geometry, HalfGeometryData.Hexagon.Block035.half0587, HalfGeometryData.Hexagon.Block035.half0587Plan⟩⟩, -- case0391
  ⟨196, 1, .bounds ⟨GramData.Hexagon.Block035.half0588, GramData.Hexagon.Block035.half0588Geometry, HalfGeometryData.Hexagon.Block035.half0588, HalfGeometryData.Hexagon.Block035.half0588Plan⟩ ⟨GramData.Hexagon.Block035.half0589, GramData.Hexagon.Block035.half0589Geometry, HalfGeometryData.Hexagon.Block035.half0589, HalfGeometryData.Hexagon.Block035.half0589Plan⟩⟩, -- case0392
  ⟨196, 2, .bounds ⟨GramData.Hexagon.Block035.half0588, GramData.Hexagon.Block035.half0588Geometry, HalfGeometryData.Hexagon.Block035.half0588, HalfGeometryData.Hexagon.Block035.half0588Plan⟩ ⟨GramData.Hexagon.Block035.half0590, GramData.Hexagon.Block035.half0590Geometry, HalfGeometryData.Hexagon.Block035.half0590, HalfGeometryData.Hexagon.Block035.half0590Plan⟩⟩, -- case0393
  ⟨197, 1, .bounds ⟨GramData.Hexagon.Block035.half0591, GramData.Hexagon.Block035.half0591Geometry, HalfGeometryData.Hexagon.Block035.half0591, HalfGeometryData.Hexagon.Block035.half0591Plan⟩ ⟨GramData.Hexagon.Block035.half0592, GramData.Hexagon.Block035.half0592Geometry, HalfGeometryData.Hexagon.Block035.half0592, HalfGeometryData.Hexagon.Block035.half0592Plan⟩⟩, -- case0394
  ⟨197, 2, .bounds ⟨GramData.Hexagon.Block035.half0591, GramData.Hexagon.Block035.half0591Geometry, HalfGeometryData.Hexagon.Block035.half0591, HalfGeometryData.Hexagon.Block035.half0591Plan⟩ ⟨GramData.Hexagon.Block035.half0593, GramData.Hexagon.Block035.half0593Geometry, HalfGeometryData.Hexagon.Block035.half0593, HalfGeometryData.Hexagon.Block035.half0593Plan⟩⟩, -- case0395
  ⟨198, 1, .bounds ⟨GramData.Hexagon.Block035.half0594, GramData.Hexagon.Block035.half0594Geometry, HalfGeometryData.Hexagon.Block035.half0594, HalfGeometryData.Hexagon.Block035.half0594Plan⟩ ⟨GramData.Hexagon.Block035.half0595, GramData.Hexagon.Block035.half0595Geometry, HalfGeometryData.Hexagon.Block035.half0595, HalfGeometryData.Hexagon.Block035.half0595Plan⟩⟩, -- case0396
  ⟨198, 2, .bounds ⟨GramData.Hexagon.Block035.half0594, GramData.Hexagon.Block035.half0594Geometry, HalfGeometryData.Hexagon.Block035.half0594, HalfGeometryData.Hexagon.Block035.half0594Plan⟩ ⟨GramData.Hexagon.Block035.half0596, GramData.Hexagon.Block035.half0596Geometry, HalfGeometryData.Hexagon.Block035.half0596, HalfGeometryData.Hexagon.Block035.half0596Plan⟩⟩, -- case0397
  ⟨199, 1, .bounds ⟨GramData.Hexagon.Block035.half0597, GramData.Hexagon.Block035.half0597Geometry, HalfGeometryData.Hexagon.Block035.half0597, HalfGeometryData.Hexagon.Block035.half0597Plan⟩ ⟨GramData.Hexagon.Block035.half0598, GramData.Hexagon.Block035.half0598Geometry, HalfGeometryData.Hexagon.Block035.half0598, HalfGeometryData.Hexagon.Block035.half0598Plan⟩⟩, -- case0398
  ⟨199, 2, .bounds ⟨GramData.Hexagon.Block035.half0597, GramData.Hexagon.Block035.half0597Geometry, HalfGeometryData.Hexagon.Block035.half0597, HalfGeometryData.Hexagon.Block035.half0597Plan⟩ ⟨GramData.Hexagon.Block035.half0599, GramData.Hexagon.Block035.half0599Geometry, HalfGeometryData.Hexagon.Block035.half0599, HalfGeometryData.Hexagon.Block035.half0599Plan⟩⟩ -- case0399
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block034.half0576_check, GramData.Hexagon.Block034.half0576_role_check,
    HalfGeometryData.Hexagon.Block034.half0576_check, HalfGeometryData.Hexagon.Block034.half0576_plan_check,
    GramData.Hexagon.Block034.half0577_check, GramData.Hexagon.Block034.half0577_role_check,
    HalfGeometryData.Hexagon.Block034.half0577_check, HalfGeometryData.Hexagon.Block034.half0577_plan_check,
    GramData.Hexagon.Block034.half0578_check, GramData.Hexagon.Block034.half0578_role_check,
    HalfGeometryData.Hexagon.Block034.half0578_check, HalfGeometryData.Hexagon.Block034.half0578_plan_check,
    GramData.Hexagon.Block034.half0579_check, GramData.Hexagon.Block034.half0579_role_check,
    HalfGeometryData.Hexagon.Block034.half0579_check, HalfGeometryData.Hexagon.Block034.half0579_plan_check,
    GramData.Hexagon.Block034.half0580_check, GramData.Hexagon.Block034.half0580_role_check,
    HalfGeometryData.Hexagon.Block034.half0580_check, HalfGeometryData.Hexagon.Block034.half0580_plan_check,
    GramData.Hexagon.Block034.half0581_check, GramData.Hexagon.Block034.half0581_role_check,
    HalfGeometryData.Hexagon.Block034.half0581_check, HalfGeometryData.Hexagon.Block034.half0581_plan_check,
    GramData.Hexagon.Block034.half0582_check, GramData.Hexagon.Block034.half0582_role_check,
    HalfGeometryData.Hexagon.Block034.half0582_check, HalfGeometryData.Hexagon.Block034.half0582_plan_check,
    GramData.Hexagon.Block034.half0583_check, GramData.Hexagon.Block034.half0583_role_check,
    HalfGeometryData.Hexagon.Block034.half0583_check, HalfGeometryData.Hexagon.Block034.half0583_plan_check,
    GramData.Hexagon.Block035.half0584_check, GramData.Hexagon.Block035.half0584_role_check,
    HalfGeometryData.Hexagon.Block035.half0584_check, HalfGeometryData.Hexagon.Block035.half0584_plan_check,
    GramData.Hexagon.Block035.half0585_check, GramData.Hexagon.Block035.half0585_role_check,
    HalfGeometryData.Hexagon.Block035.half0585_check, HalfGeometryData.Hexagon.Block035.half0585_plan_check,
    GramData.Hexagon.Block035.half0586_check, GramData.Hexagon.Block035.half0586_role_check,
    HalfGeometryData.Hexagon.Block035.half0586_check, HalfGeometryData.Hexagon.Block035.half0586_plan_check,
    GramData.Hexagon.Block035.half0587_check, GramData.Hexagon.Block035.half0587_role_check,
    HalfGeometryData.Hexagon.Block035.half0587_check, HalfGeometryData.Hexagon.Block035.half0587_plan_check,
    GramData.Hexagon.Block035.half0588_check, GramData.Hexagon.Block035.half0588_role_check,
    HalfGeometryData.Hexagon.Block035.half0588_check, HalfGeometryData.Hexagon.Block035.half0588_plan_check,
    GramData.Hexagon.Block035.half0589_check, GramData.Hexagon.Block035.half0589_role_check,
    HalfGeometryData.Hexagon.Block035.half0589_check, HalfGeometryData.Hexagon.Block035.half0589_plan_check,
    GramData.Hexagon.Block035.half0590_check, GramData.Hexagon.Block035.half0590_role_check,
    HalfGeometryData.Hexagon.Block035.half0590_check, HalfGeometryData.Hexagon.Block035.half0590_plan_check,
    GramData.Hexagon.Block035.half0591_check, GramData.Hexagon.Block035.half0591_role_check,
    HalfGeometryData.Hexagon.Block035.half0591_check, HalfGeometryData.Hexagon.Block035.half0591_plan_check,
    GramData.Hexagon.Block035.half0592_check, GramData.Hexagon.Block035.half0592_role_check,
    HalfGeometryData.Hexagon.Block035.half0592_check, HalfGeometryData.Hexagon.Block035.half0592_plan_check,
    GramData.Hexagon.Block035.half0593_check, GramData.Hexagon.Block035.half0593_role_check,
    HalfGeometryData.Hexagon.Block035.half0593_check, HalfGeometryData.Hexagon.Block035.half0593_plan_check,
    GramData.Hexagon.Block035.half0594_check, GramData.Hexagon.Block035.half0594_role_check,
    HalfGeometryData.Hexagon.Block035.half0594_check, HalfGeometryData.Hexagon.Block035.half0594_plan_check,
    GramData.Hexagon.Block035.half0595_check, GramData.Hexagon.Block035.half0595_role_check,
    HalfGeometryData.Hexagon.Block035.half0595_check, HalfGeometryData.Hexagon.Block035.half0595_plan_check,
    GramData.Hexagon.Block035.half0596_check, GramData.Hexagon.Block035.half0596_role_check,
    HalfGeometryData.Hexagon.Block035.half0596_check, HalfGeometryData.Hexagon.Block035.half0596_plan_check,
    GramData.Hexagon.Block035.half0597_check, GramData.Hexagon.Block035.half0597_role_check,
    HalfGeometryData.Hexagon.Block035.half0597_check, HalfGeometryData.Hexagon.Block035.half0597_plan_check,
    GramData.Hexagon.Block035.half0598_check, GramData.Hexagon.Block035.half0598_role_check,
    HalfGeometryData.Hexagon.Block035.half0598_check, HalfGeometryData.Hexagon.Block035.half0598_plan_check,
    GramData.Hexagon.Block035.half0599_check, GramData.Hexagon.Block035.half0599_role_check,
    HalfGeometryData.Hexagon.Block035.half0599_check, HalfGeometryData.Hexagon.Block035.half0599_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block024
