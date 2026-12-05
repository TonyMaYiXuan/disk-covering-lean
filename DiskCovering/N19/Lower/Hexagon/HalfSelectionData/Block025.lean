module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block036
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block037
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block025
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨200, 1, .bounds ⟨GramData.Block036.half0600, GramData.Block036.half0600Geometry, HalfGeometryData.Block036.half0600, HalfGeometryData.Block036.half0600Plan⟩ ⟨GramData.Block036.half0601, GramData.Block036.half0601Geometry, HalfGeometryData.Block036.half0601, HalfGeometryData.Block036.half0601Plan⟩⟩, -- case0400
  ⟨200, 2, .bounds ⟨GramData.Block036.half0600, GramData.Block036.half0600Geometry, HalfGeometryData.Block036.half0600, HalfGeometryData.Block036.half0600Plan⟩ ⟨GramData.Block036.half0602, GramData.Block036.half0602Geometry, HalfGeometryData.Block036.half0602, HalfGeometryData.Block036.half0602Plan⟩⟩, -- case0401
  ⟨201, 1, .bounds ⟨GramData.Block036.half0603, GramData.Block036.half0603Geometry, HalfGeometryData.Block036.half0603, HalfGeometryData.Block036.half0603Plan⟩ ⟨GramData.Block036.half0604, GramData.Block036.half0604Geometry, HalfGeometryData.Block036.half0604, HalfGeometryData.Block036.half0604Plan⟩⟩, -- case0402
  ⟨201, 2, .bounds ⟨GramData.Block036.half0603, GramData.Block036.half0603Geometry, HalfGeometryData.Block036.half0603, HalfGeometryData.Block036.half0603Plan⟩ ⟨GramData.Block036.half0605, GramData.Block036.half0605Geometry, HalfGeometryData.Block036.half0605, HalfGeometryData.Block036.half0605Plan⟩⟩, -- case0403
  ⟨202, 1, .bounds ⟨GramData.Block036.half0606, GramData.Block036.half0606Geometry, HalfGeometryData.Block036.half0606, HalfGeometryData.Block036.half0606Plan⟩ ⟨GramData.Block036.half0607, GramData.Block036.half0607Geometry, HalfGeometryData.Block036.half0607, HalfGeometryData.Block036.half0607Plan⟩⟩, -- case0404
  ⟨202, 2, .bounds ⟨GramData.Block036.half0606, GramData.Block036.half0606Geometry, HalfGeometryData.Block036.half0606, HalfGeometryData.Block036.half0606Plan⟩ ⟨GramData.Block036.half0608, GramData.Block036.half0608Geometry, HalfGeometryData.Block036.half0608, HalfGeometryData.Block036.half0608Plan⟩⟩, -- case0405
  ⟨203, 1, .bounds ⟨GramData.Block036.half0609, GramData.Block036.half0609Geometry, HalfGeometryData.Block036.half0609, HalfGeometryData.Block036.half0609Plan⟩ ⟨GramData.Block036.half0610, GramData.Block036.half0610Geometry, HalfGeometryData.Block036.half0610, HalfGeometryData.Block036.half0610Plan⟩⟩, -- case0406
  ⟨203, 2, .bounds ⟨GramData.Block036.half0609, GramData.Block036.half0609Geometry, HalfGeometryData.Block036.half0609, HalfGeometryData.Block036.half0609Plan⟩ ⟨GramData.Block036.half0611, GramData.Block036.half0611Geometry, HalfGeometryData.Block036.half0611, HalfGeometryData.Block036.half0611Plan⟩⟩, -- case0407
  ⟨204, 1, .bounds ⟨GramData.Block036.half0612, GramData.Block036.half0612Geometry, HalfGeometryData.Block036.half0612, HalfGeometryData.Block036.half0612Plan⟩ ⟨GramData.Block036.half0613, GramData.Block036.half0613Geometry, HalfGeometryData.Block036.half0613, HalfGeometryData.Block036.half0613Plan⟩⟩, -- case0408
  ⟨204, 2, .bounds ⟨GramData.Block036.half0612, GramData.Block036.half0612Geometry, HalfGeometryData.Block036.half0612, HalfGeometryData.Block036.half0612Plan⟩ ⟨GramData.Block036.half0614, GramData.Block036.half0614Geometry, HalfGeometryData.Block036.half0614, HalfGeometryData.Block036.half0614Plan⟩⟩, -- case0409
  ⟨205, 1, .bounds ⟨GramData.Block036.half0615, GramData.Block036.half0615Geometry, HalfGeometryData.Block036.half0615, HalfGeometryData.Block036.half0615Plan⟩ ⟨GramData.Block037.half0616, GramData.Block037.half0616Geometry, HalfGeometryData.Block037.half0616, HalfGeometryData.Block037.half0616Plan⟩⟩, -- case0410
  ⟨205, 2, .bounds ⟨GramData.Block036.half0615, GramData.Block036.half0615Geometry, HalfGeometryData.Block036.half0615, HalfGeometryData.Block036.half0615Plan⟩ ⟨GramData.Block037.half0617, GramData.Block037.half0617Geometry, HalfGeometryData.Block037.half0617, HalfGeometryData.Block037.half0617Plan⟩⟩, -- case0411
  ⟨206, 1, .bounds ⟨GramData.Block037.half0618, GramData.Block037.half0618Geometry, HalfGeometryData.Block037.half0618, HalfGeometryData.Block037.half0618Plan⟩ ⟨GramData.Block037.half0619, GramData.Block037.half0619Geometry, HalfGeometryData.Block037.half0619, HalfGeometryData.Block037.half0619Plan⟩⟩, -- case0412
  ⟨206, 2, .bounds ⟨GramData.Block037.half0618, GramData.Block037.half0618Geometry, HalfGeometryData.Block037.half0618, HalfGeometryData.Block037.half0618Plan⟩ ⟨GramData.Block037.half0620, GramData.Block037.half0620Geometry, HalfGeometryData.Block037.half0620, HalfGeometryData.Block037.half0620Plan⟩⟩, -- case0413
  ⟨207, 1, .bounds ⟨GramData.Block037.half0621, GramData.Block037.half0621Geometry, HalfGeometryData.Block037.half0621, HalfGeometryData.Block037.half0621Plan⟩ ⟨GramData.Block037.half0622, GramData.Block037.half0622Geometry, HalfGeometryData.Block037.half0622, HalfGeometryData.Block037.half0622Plan⟩⟩, -- case0414
  ⟨207, 2, .bounds ⟨GramData.Block037.half0621, GramData.Block037.half0621Geometry, HalfGeometryData.Block037.half0621, HalfGeometryData.Block037.half0621Plan⟩ ⟨GramData.Block037.half0623, GramData.Block037.half0623Geometry, HalfGeometryData.Block037.half0623, HalfGeometryData.Block037.half0623Plan⟩⟩ -- case0415
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block036.half0600_check, GramData.Block036.half0600_role_check,
    HalfGeometryData.Block036.half0600_check, HalfGeometryData.Block036.half0600_plan_check,
    GramData.Block036.half0601_check, GramData.Block036.half0601_role_check,
    HalfGeometryData.Block036.half0601_check, HalfGeometryData.Block036.half0601_plan_check,
    GramData.Block036.half0602_check, GramData.Block036.half0602_role_check,
    HalfGeometryData.Block036.half0602_check, HalfGeometryData.Block036.half0602_plan_check,
    GramData.Block036.half0603_check, GramData.Block036.half0603_role_check,
    HalfGeometryData.Block036.half0603_check, HalfGeometryData.Block036.half0603_plan_check,
    GramData.Block036.half0604_check, GramData.Block036.half0604_role_check,
    HalfGeometryData.Block036.half0604_check, HalfGeometryData.Block036.half0604_plan_check,
    GramData.Block036.half0605_check, GramData.Block036.half0605_role_check,
    HalfGeometryData.Block036.half0605_check, HalfGeometryData.Block036.half0605_plan_check,
    GramData.Block036.half0606_check, GramData.Block036.half0606_role_check,
    HalfGeometryData.Block036.half0606_check, HalfGeometryData.Block036.half0606_plan_check,
    GramData.Block036.half0607_check, GramData.Block036.half0607_role_check,
    HalfGeometryData.Block036.half0607_check, HalfGeometryData.Block036.half0607_plan_check,
    GramData.Block036.half0608_check, GramData.Block036.half0608_role_check,
    HalfGeometryData.Block036.half0608_check, HalfGeometryData.Block036.half0608_plan_check,
    GramData.Block036.half0609_check, GramData.Block036.half0609_role_check,
    HalfGeometryData.Block036.half0609_check, HalfGeometryData.Block036.half0609_plan_check,
    GramData.Block036.half0610_check, GramData.Block036.half0610_role_check,
    HalfGeometryData.Block036.half0610_check, HalfGeometryData.Block036.half0610_plan_check,
    GramData.Block036.half0611_check, GramData.Block036.half0611_role_check,
    HalfGeometryData.Block036.half0611_check, HalfGeometryData.Block036.half0611_plan_check,
    GramData.Block036.half0612_check, GramData.Block036.half0612_role_check,
    HalfGeometryData.Block036.half0612_check, HalfGeometryData.Block036.half0612_plan_check,
    GramData.Block036.half0613_check, GramData.Block036.half0613_role_check,
    HalfGeometryData.Block036.half0613_check, HalfGeometryData.Block036.half0613_plan_check,
    GramData.Block036.half0614_check, GramData.Block036.half0614_role_check,
    HalfGeometryData.Block036.half0614_check, HalfGeometryData.Block036.half0614_plan_check,
    GramData.Block036.half0615_check, GramData.Block036.half0615_role_check,
    HalfGeometryData.Block036.half0615_check, HalfGeometryData.Block036.half0615_plan_check,
    GramData.Block037.half0616_check, GramData.Block037.half0616_role_check,
    HalfGeometryData.Block037.half0616_check, HalfGeometryData.Block037.half0616_plan_check,
    GramData.Block037.half0617_check, GramData.Block037.half0617_role_check,
    HalfGeometryData.Block037.half0617_check, HalfGeometryData.Block037.half0617_plan_check,
    GramData.Block037.half0618_check, GramData.Block037.half0618_role_check,
    HalfGeometryData.Block037.half0618_check, HalfGeometryData.Block037.half0618_plan_check,
    GramData.Block037.half0619_check, GramData.Block037.half0619_role_check,
    HalfGeometryData.Block037.half0619_check, HalfGeometryData.Block037.half0619_plan_check,
    GramData.Block037.half0620_check, GramData.Block037.half0620_role_check,
    HalfGeometryData.Block037.half0620_check, HalfGeometryData.Block037.half0620_plan_check,
    GramData.Block037.half0621_check, GramData.Block037.half0621_role_check,
    HalfGeometryData.Block037.half0621_check, HalfGeometryData.Block037.half0621_plan_check,
    GramData.Block037.half0622_check, GramData.Block037.half0622_role_check,
    HalfGeometryData.Block037.half0622_check, HalfGeometryData.Block037.half0622_plan_check,
    GramData.Block037.half0623_check, GramData.Block037.half0623_role_check,
    HalfGeometryData.Block037.half0623_check, HalfGeometryData.Block037.half0623_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block025
