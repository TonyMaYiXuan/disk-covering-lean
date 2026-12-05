module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block031
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block032
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block022
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨176, 1, .bounds ⟨GramData.Block031.half0528, GramData.Block031.half0528Geometry, HalfGeometryData.Block031.half0528, HalfGeometryData.Block031.half0528Plan⟩ ⟨GramData.Block031.half0529, GramData.Block031.half0529Geometry, HalfGeometryData.Block031.half0529, HalfGeometryData.Block031.half0529Plan⟩⟩, -- case0352
  ⟨176, 2, .bounds ⟨GramData.Block031.half0528, GramData.Block031.half0528Geometry, HalfGeometryData.Block031.half0528, HalfGeometryData.Block031.half0528Plan⟩ ⟨GramData.Block031.half0530, GramData.Block031.half0530Geometry, HalfGeometryData.Block031.half0530, HalfGeometryData.Block031.half0530Plan⟩⟩, -- case0353
  ⟨177, 1, .bounds ⟨GramData.Block031.half0531, GramData.Block031.half0531Geometry, HalfGeometryData.Block031.half0531, HalfGeometryData.Block031.half0531Plan⟩ ⟨GramData.Block031.half0532, GramData.Block031.half0532Geometry, HalfGeometryData.Block031.half0532, HalfGeometryData.Block031.half0532Plan⟩⟩, -- case0354
  ⟨177, 2, .bounds ⟨GramData.Block031.half0531, GramData.Block031.half0531Geometry, HalfGeometryData.Block031.half0531, HalfGeometryData.Block031.half0531Plan⟩ ⟨GramData.Block031.half0533, GramData.Block031.half0533Geometry, HalfGeometryData.Block031.half0533, HalfGeometryData.Block031.half0533Plan⟩⟩, -- case0355
  ⟨178, 1, .bounds ⟨GramData.Block031.half0534, GramData.Block031.half0534Geometry, HalfGeometryData.Block031.half0534, HalfGeometryData.Block031.half0534Plan⟩ ⟨GramData.Block031.half0535, GramData.Block031.half0535Geometry, HalfGeometryData.Block031.half0535, HalfGeometryData.Block031.half0535Plan⟩⟩, -- case0356
  ⟨178, 2, .bounds ⟨GramData.Block031.half0534, GramData.Block031.half0534Geometry, HalfGeometryData.Block031.half0534, HalfGeometryData.Block031.half0534Plan⟩ ⟨GramData.Block032.half0536, GramData.Block032.half0536Geometry, HalfGeometryData.Block032.half0536, HalfGeometryData.Block032.half0536Plan⟩⟩, -- case0357
  ⟨179, 1, .bounds ⟨GramData.Block032.half0537, GramData.Block032.half0537Geometry, HalfGeometryData.Block032.half0537, HalfGeometryData.Block032.half0537Plan⟩ ⟨GramData.Block032.half0538, GramData.Block032.half0538Geometry, HalfGeometryData.Block032.half0538, HalfGeometryData.Block032.half0538Plan⟩⟩, -- case0358
  ⟨179, 2, .bounds ⟨GramData.Block032.half0537, GramData.Block032.half0537Geometry, HalfGeometryData.Block032.half0537, HalfGeometryData.Block032.half0537Plan⟩ ⟨GramData.Block032.half0539, GramData.Block032.half0539Geometry, HalfGeometryData.Block032.half0539, HalfGeometryData.Block032.half0539Plan⟩⟩, -- case0359
  ⟨180, 1, .bounds ⟨GramData.Block032.half0540, GramData.Block032.half0540Geometry, HalfGeometryData.Block032.half0540, HalfGeometryData.Block032.half0540Plan⟩ ⟨GramData.Block032.half0541, GramData.Block032.half0541Geometry, HalfGeometryData.Block032.half0541, HalfGeometryData.Block032.half0541Plan⟩⟩, -- case0360
  ⟨180, 2, .bounds ⟨GramData.Block032.half0540, GramData.Block032.half0540Geometry, HalfGeometryData.Block032.half0540, HalfGeometryData.Block032.half0540Plan⟩ ⟨GramData.Block032.half0542, GramData.Block032.half0542Geometry, HalfGeometryData.Block032.half0542, HalfGeometryData.Block032.half0542Plan⟩⟩, -- case0361
  ⟨181, 1, .bounds ⟨GramData.Block032.half0543, GramData.Block032.half0543Geometry, HalfGeometryData.Block032.half0543, HalfGeometryData.Block032.half0543Plan⟩ ⟨GramData.Block032.half0544, GramData.Block032.half0544Geometry, HalfGeometryData.Block032.half0544, HalfGeometryData.Block032.half0544Plan⟩⟩, -- case0362
  ⟨181, 2, .bounds ⟨GramData.Block032.half0543, GramData.Block032.half0543Geometry, HalfGeometryData.Block032.half0543, HalfGeometryData.Block032.half0543Plan⟩ ⟨GramData.Block032.half0545, GramData.Block032.half0545Geometry, HalfGeometryData.Block032.half0545, HalfGeometryData.Block032.half0545Plan⟩⟩, -- case0363
  ⟨182, 1, .bounds ⟨GramData.Block032.half0546, GramData.Block032.half0546Geometry, HalfGeometryData.Block032.half0546, HalfGeometryData.Block032.half0546Plan⟩ ⟨GramData.Block032.half0547, GramData.Block032.half0547Geometry, HalfGeometryData.Block032.half0547, HalfGeometryData.Block032.half0547Plan⟩⟩, -- case0364
  ⟨182, 2, .bounds ⟨GramData.Block032.half0546, GramData.Block032.half0546Geometry, HalfGeometryData.Block032.half0546, HalfGeometryData.Block032.half0546Plan⟩ ⟨GramData.Block032.half0548, GramData.Block032.half0548Geometry, HalfGeometryData.Block032.half0548, HalfGeometryData.Block032.half0548Plan⟩⟩, -- case0365
  ⟨183, 1, .bounds ⟨GramData.Block032.half0549, GramData.Block032.half0549Geometry, HalfGeometryData.Block032.half0549, HalfGeometryData.Block032.half0549Plan⟩ ⟨GramData.Block032.half0550, GramData.Block032.half0550Geometry, HalfGeometryData.Block032.half0550, HalfGeometryData.Block032.half0550Plan⟩⟩, -- case0366
  ⟨183, 2, .bounds ⟨GramData.Block032.half0549, GramData.Block032.half0549Geometry, HalfGeometryData.Block032.half0549, HalfGeometryData.Block032.half0549Plan⟩ ⟨GramData.Block032.half0551, GramData.Block032.half0551Geometry, HalfGeometryData.Block032.half0551, HalfGeometryData.Block032.half0551Plan⟩⟩ -- case0367
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block031.half0528_check, GramData.Block031.half0528_role_check,
    HalfGeometryData.Block031.half0528_check, HalfGeometryData.Block031.half0528_plan_check,
    GramData.Block031.half0529_check, GramData.Block031.half0529_role_check,
    HalfGeometryData.Block031.half0529_check, HalfGeometryData.Block031.half0529_plan_check,
    GramData.Block031.half0530_check, GramData.Block031.half0530_role_check,
    HalfGeometryData.Block031.half0530_check, HalfGeometryData.Block031.half0530_plan_check,
    GramData.Block031.half0531_check, GramData.Block031.half0531_role_check,
    HalfGeometryData.Block031.half0531_check, HalfGeometryData.Block031.half0531_plan_check,
    GramData.Block031.half0532_check, GramData.Block031.half0532_role_check,
    HalfGeometryData.Block031.half0532_check, HalfGeometryData.Block031.half0532_plan_check,
    GramData.Block031.half0533_check, GramData.Block031.half0533_role_check,
    HalfGeometryData.Block031.half0533_check, HalfGeometryData.Block031.half0533_plan_check,
    GramData.Block031.half0534_check, GramData.Block031.half0534_role_check,
    HalfGeometryData.Block031.half0534_check, HalfGeometryData.Block031.half0534_plan_check,
    GramData.Block031.half0535_check, GramData.Block031.half0535_role_check,
    HalfGeometryData.Block031.half0535_check, HalfGeometryData.Block031.half0535_plan_check,
    GramData.Block032.half0536_check, GramData.Block032.half0536_role_check,
    HalfGeometryData.Block032.half0536_check, HalfGeometryData.Block032.half0536_plan_check,
    GramData.Block032.half0537_check, GramData.Block032.half0537_role_check,
    HalfGeometryData.Block032.half0537_check, HalfGeometryData.Block032.half0537_plan_check,
    GramData.Block032.half0538_check, GramData.Block032.half0538_role_check,
    HalfGeometryData.Block032.half0538_check, HalfGeometryData.Block032.half0538_plan_check,
    GramData.Block032.half0539_check, GramData.Block032.half0539_role_check,
    HalfGeometryData.Block032.half0539_check, HalfGeometryData.Block032.half0539_plan_check,
    GramData.Block032.half0540_check, GramData.Block032.half0540_role_check,
    HalfGeometryData.Block032.half0540_check, HalfGeometryData.Block032.half0540_plan_check,
    GramData.Block032.half0541_check, GramData.Block032.half0541_role_check,
    HalfGeometryData.Block032.half0541_check, HalfGeometryData.Block032.half0541_plan_check,
    GramData.Block032.half0542_check, GramData.Block032.half0542_role_check,
    HalfGeometryData.Block032.half0542_check, HalfGeometryData.Block032.half0542_plan_check,
    GramData.Block032.half0543_check, GramData.Block032.half0543_role_check,
    HalfGeometryData.Block032.half0543_check, HalfGeometryData.Block032.half0543_plan_check,
    GramData.Block032.half0544_check, GramData.Block032.half0544_role_check,
    HalfGeometryData.Block032.half0544_check, HalfGeometryData.Block032.half0544_plan_check,
    GramData.Block032.half0545_check, GramData.Block032.half0545_role_check,
    HalfGeometryData.Block032.half0545_check, HalfGeometryData.Block032.half0545_plan_check,
    GramData.Block032.half0546_check, GramData.Block032.half0546_role_check,
    HalfGeometryData.Block032.half0546_check, HalfGeometryData.Block032.half0546_plan_check,
    GramData.Block032.half0547_check, GramData.Block032.half0547_role_check,
    HalfGeometryData.Block032.half0547_check, HalfGeometryData.Block032.half0547_plan_check,
    GramData.Block032.half0548_check, GramData.Block032.half0548_role_check,
    HalfGeometryData.Block032.half0548_check, HalfGeometryData.Block032.half0548_plan_check,
    GramData.Block032.half0549_check, GramData.Block032.half0549_role_check,
    HalfGeometryData.Block032.half0549_check, HalfGeometryData.Block032.half0549_plan_check,
    GramData.Block032.half0550_check, GramData.Block032.half0550_role_check,
    HalfGeometryData.Block032.half0550_check, HalfGeometryData.Block032.half0550_plan_check,
    GramData.Block032.half0551_check, GramData.Block032.half0551_role_check,
    HalfGeometryData.Block032.half0551_check, HalfGeometryData.Block032.half0551_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block022
