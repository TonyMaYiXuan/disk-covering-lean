module

public import DiskCovering.N19.Lower.Hexagon.EmptyHalfData
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block015
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block016
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block011
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨88, 1, .bounds ⟨GramData.Block015.half0264, GramData.Block015.half0264Geometry, HalfGeometryData.Block015.half0264, HalfGeometryData.Block015.half0264Plan⟩ ⟨GramData.Block015.half0265, GramData.Block015.half0265Geometry, HalfGeometryData.Block015.half0265, HalfGeometryData.Block015.half0265Plan⟩⟩, -- case0176
  ⟨88, 2, .bounds ⟨GramData.Block015.half0264, GramData.Block015.half0264Geometry, HalfGeometryData.Block015.half0264, HalfGeometryData.Block015.half0264Plan⟩ ⟨GramData.Block015.half0266, GramData.Block015.half0266Geometry, HalfGeometryData.Block015.half0266, HalfGeometryData.Block015.half0266Plan⟩⟩, -- case0177
  ⟨89, 1, .bounds ⟨GramData.Block015.half0267, GramData.Block015.half0267Geometry, HalfGeometryData.Block015.half0267, HalfGeometryData.Block015.half0267Plan⟩ ⟨GramData.Block015.half0268, GramData.Block015.half0268Geometry, HalfGeometryData.Block015.half0268, HalfGeometryData.Block015.half0268Plan⟩⟩, -- case0178
  ⟨89, 2, .bounds ⟨GramData.Block015.half0267, GramData.Block015.half0267Geometry, HalfGeometryData.Block015.half0267, HalfGeometryData.Block015.half0267Plan⟩ ⟨GramData.Block015.half0269, GramData.Block015.half0269Geometry, HalfGeometryData.Block015.half0269, HalfGeometryData.Block015.half0269Plan⟩⟩, -- case0179
  ⟨90, 1, .bounds ⟨GramData.Block015.half0270, GramData.Block015.half0270Geometry, HalfGeometryData.Block015.half0270, HalfGeometryData.Block015.half0270Plan⟩ ⟨GramData.Block015.half0271, GramData.Block015.half0271Geometry, HalfGeometryData.Block015.half0271, HalfGeometryData.Block015.half0271Plan⟩⟩, -- case0180
  ⟨90, 2, .bounds ⟨GramData.Block015.half0270, GramData.Block015.half0270Geometry, HalfGeometryData.Block015.half0270, HalfGeometryData.Block015.half0270Plan⟩ ⟨GramData.Block015.half0272, GramData.Block015.half0272Geometry, HalfGeometryData.Block015.half0272, HalfGeometryData.Block015.half0272Plan⟩⟩, -- case0181
  ⟨91, 1, .bounds ⟨GramData.Block015.half0273, GramData.Block015.half0273Geometry, HalfGeometryData.Block015.half0273, HalfGeometryData.Block015.half0273Plan⟩ ⟨GramData.Block015.half0274, GramData.Block015.half0274Geometry, HalfGeometryData.Block015.half0274, HalfGeometryData.Block015.half0274Plan⟩⟩, -- case0182
  ⟨91, 2, .bounds ⟨GramData.Block015.half0273, GramData.Block015.half0273Geometry, HalfGeometryData.Block015.half0273, HalfGeometryData.Block015.half0273Plan⟩ ⟨GramData.Block015.half0275, GramData.Block015.half0275Geometry, HalfGeometryData.Block015.half0275, HalfGeometryData.Block015.half0275Plan⟩⟩, -- case0183
  ⟨92, 1, .bounds ⟨GramData.Block015.half0276, GramData.Block015.half0276Geometry, HalfGeometryData.Block015.half0276, HalfGeometryData.Block015.half0276Plan⟩ ⟨GramData.Block016.half0277, GramData.Block016.half0277Geometry, HalfGeometryData.Block016.half0277, HalfGeometryData.Block016.half0277Plan⟩⟩, -- case0184
  ⟨92, 2, .bounds ⟨GramData.Block015.half0276, GramData.Block015.half0276Geometry, HalfGeometryData.Block015.half0276, HalfGeometryData.Block015.half0276Plan⟩ ⟨GramData.Block016.half0278, GramData.Block016.half0278Geometry, HalfGeometryData.Block016.half0278, HalfGeometryData.Block016.half0278Plan⟩⟩, -- case0185
  ⟨93, 1, .bounds ⟨GramData.Block016.half0279, GramData.Block016.half0279Geometry, HalfGeometryData.Block016.half0279, HalfGeometryData.Block016.half0279Plan⟩ ⟨GramData.Block016.half0280, GramData.Block016.half0280Geometry, HalfGeometryData.Block016.half0280, HalfGeometryData.Block016.half0280Plan⟩⟩, -- case0186
  ⟨93, 2, .infeasible ⟨GramData.Block016.half0281, GramData.Block016.half0281Geometry, HalfGeometryData.Block016.half0281, HalfGeometryData.Block016.half0281Plan⟩⟩, -- case0187
  ⟨94, 1, .empty EmptyHalfData.empty0282⟩, -- case0188
  ⟨94, 2, .empty EmptyHalfData.empty0282⟩, -- case0189
  ⟨95, 1, .bounds ⟨GramData.Block016.half0285, GramData.Block016.half0285Geometry, HalfGeometryData.Block016.half0285, HalfGeometryData.Block016.half0285Plan⟩ ⟨GramData.Block016.half0286, GramData.Block016.half0286Geometry, HalfGeometryData.Block016.half0286, HalfGeometryData.Block016.half0286Plan⟩⟩, -- case0190
  ⟨95, 2, .bounds ⟨GramData.Block016.half0285, GramData.Block016.half0285Geometry, HalfGeometryData.Block016.half0285, HalfGeometryData.Block016.half0285Plan⟩ ⟨GramData.Block016.half0287, GramData.Block016.half0287Geometry, HalfGeometryData.Block016.half0287, HalfGeometryData.Block016.half0287Plan⟩⟩ -- case0191
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block015.half0264_check, GramData.Block015.half0264_role_check,
    HalfGeometryData.Block015.half0264_check, HalfGeometryData.Block015.half0264_plan_check,
    GramData.Block015.half0265_check, GramData.Block015.half0265_role_check,
    HalfGeometryData.Block015.half0265_check, HalfGeometryData.Block015.half0265_plan_check,
    GramData.Block015.half0266_check, GramData.Block015.half0266_role_check,
    HalfGeometryData.Block015.half0266_check, HalfGeometryData.Block015.half0266_plan_check,
    GramData.Block015.half0267_check, GramData.Block015.half0267_role_check,
    HalfGeometryData.Block015.half0267_check, HalfGeometryData.Block015.half0267_plan_check,
    GramData.Block015.half0268_check, GramData.Block015.half0268_role_check,
    HalfGeometryData.Block015.half0268_check, HalfGeometryData.Block015.half0268_plan_check,
    GramData.Block015.half0269_check, GramData.Block015.half0269_role_check,
    HalfGeometryData.Block015.half0269_check, HalfGeometryData.Block015.half0269_plan_check,
    GramData.Block015.half0270_check, GramData.Block015.half0270_role_check,
    HalfGeometryData.Block015.half0270_check, HalfGeometryData.Block015.half0270_plan_check,
    GramData.Block015.half0271_check, GramData.Block015.half0271_role_check,
    HalfGeometryData.Block015.half0271_check, HalfGeometryData.Block015.half0271_plan_check,
    GramData.Block015.half0272_check, GramData.Block015.half0272_role_check,
    HalfGeometryData.Block015.half0272_check, HalfGeometryData.Block015.half0272_plan_check,
    GramData.Block015.half0273_check, GramData.Block015.half0273_role_check,
    HalfGeometryData.Block015.half0273_check, HalfGeometryData.Block015.half0273_plan_check,
    GramData.Block015.half0274_check, GramData.Block015.half0274_role_check,
    HalfGeometryData.Block015.half0274_check, HalfGeometryData.Block015.half0274_plan_check,
    GramData.Block015.half0275_check, GramData.Block015.half0275_role_check,
    HalfGeometryData.Block015.half0275_check, HalfGeometryData.Block015.half0275_plan_check,
    GramData.Block015.half0276_check, GramData.Block015.half0276_role_check,
    HalfGeometryData.Block015.half0276_check, HalfGeometryData.Block015.half0276_plan_check,
    GramData.Block016.half0277_check, GramData.Block016.half0277_role_check,
    HalfGeometryData.Block016.half0277_check, HalfGeometryData.Block016.half0277_plan_check,
    GramData.Block016.half0278_check, GramData.Block016.half0278_role_check,
    HalfGeometryData.Block016.half0278_check, HalfGeometryData.Block016.half0278_plan_check,
    GramData.Block016.half0279_check, GramData.Block016.half0279_role_check,
    HalfGeometryData.Block016.half0279_check, HalfGeometryData.Block016.half0279_plan_check,
    GramData.Block016.half0280_check, GramData.Block016.half0280_role_check,
    HalfGeometryData.Block016.half0280_check, HalfGeometryData.Block016.half0280_plan_check,
    GramData.Block016.half0281_check, GramData.Block016.half0281_role_check,
    HalfGeometryData.Block016.half0281_check, HalfGeometryData.Block016.half0281_plan_check,
    EmptyHalfData.empty0282_check, EmptyHalfData.empty0282_role_check,
    GramData.Block016.half0285_check, GramData.Block016.half0285_role_check,
    HalfGeometryData.Block016.half0285_check, HalfGeometryData.Block016.half0285_plan_check,
    GramData.Block016.half0286_check, GramData.Block016.half0286_role_check,
    HalfGeometryData.Block016.half0286_check, HalfGeometryData.Block016.half0286_plan_check,
    GramData.Block016.half0287_check, GramData.Block016.half0287_role_check,
    HalfGeometryData.Block016.half0287_check, HalfGeometryData.Block016.half0287_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block011
