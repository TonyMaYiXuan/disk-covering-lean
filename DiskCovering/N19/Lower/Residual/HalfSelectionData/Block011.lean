module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block015
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block016
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block011
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨88, 1, .bounds ⟨GramData.Hexagon.Block015.half0264, GramData.Hexagon.Block015.half0264Geometry, HalfGeometryData.Hexagon.Block015.half0264, HalfGeometryData.Hexagon.Block015.half0264Plan⟩ ⟨GramData.Hexagon.Block015.half0265, GramData.Hexagon.Block015.half0265Geometry, HalfGeometryData.Hexagon.Block015.half0265, HalfGeometryData.Hexagon.Block015.half0265Plan⟩⟩, -- case0176
  ⟨88, 2, .bounds ⟨GramData.Hexagon.Block015.half0264, GramData.Hexagon.Block015.half0264Geometry, HalfGeometryData.Hexagon.Block015.half0264, HalfGeometryData.Hexagon.Block015.half0264Plan⟩ ⟨GramData.Hexagon.Block015.half0266, GramData.Hexagon.Block015.half0266Geometry, HalfGeometryData.Hexagon.Block015.half0266, HalfGeometryData.Hexagon.Block015.half0266Plan⟩⟩, -- case0177
  ⟨89, 1, .bounds ⟨GramData.Hexagon.Block015.half0267, GramData.Hexagon.Block015.half0267Geometry, HalfGeometryData.Hexagon.Block015.half0267, HalfGeometryData.Hexagon.Block015.half0267Plan⟩ ⟨GramData.Hexagon.Block015.half0268, GramData.Hexagon.Block015.half0268Geometry, HalfGeometryData.Hexagon.Block015.half0268, HalfGeometryData.Hexagon.Block015.half0268Plan⟩⟩, -- case0178
  ⟨89, 2, .bounds ⟨GramData.Hexagon.Block015.half0267, GramData.Hexagon.Block015.half0267Geometry, HalfGeometryData.Hexagon.Block015.half0267, HalfGeometryData.Hexagon.Block015.half0267Plan⟩ ⟨GramData.Hexagon.Block015.half0269, GramData.Hexagon.Block015.half0269Geometry, HalfGeometryData.Hexagon.Block015.half0269, HalfGeometryData.Hexagon.Block015.half0269Plan⟩⟩, -- case0179
  ⟨90, 1, .bounds ⟨GramData.Hexagon.Block015.half0270, GramData.Hexagon.Block015.half0270Geometry, HalfGeometryData.Hexagon.Block015.half0270, HalfGeometryData.Hexagon.Block015.half0270Plan⟩ ⟨GramData.Hexagon.Block015.half0271, GramData.Hexagon.Block015.half0271Geometry, HalfGeometryData.Hexagon.Block015.half0271, HalfGeometryData.Hexagon.Block015.half0271Plan⟩⟩, -- case0180
  ⟨90, 2, .bounds ⟨GramData.Hexagon.Block015.half0270, GramData.Hexagon.Block015.half0270Geometry, HalfGeometryData.Hexagon.Block015.half0270, HalfGeometryData.Hexagon.Block015.half0270Plan⟩ ⟨GramData.Hexagon.Block015.half0272, GramData.Hexagon.Block015.half0272Geometry, HalfGeometryData.Hexagon.Block015.half0272, HalfGeometryData.Hexagon.Block015.half0272Plan⟩⟩, -- case0181
  ⟨91, 1, .bounds ⟨GramData.Hexagon.Block015.half0273, GramData.Hexagon.Block015.half0273Geometry, HalfGeometryData.Hexagon.Block015.half0273, HalfGeometryData.Hexagon.Block015.half0273Plan⟩ ⟨GramData.Hexagon.Block015.half0274, GramData.Hexagon.Block015.half0274Geometry, HalfGeometryData.Hexagon.Block015.half0274, HalfGeometryData.Hexagon.Block015.half0274Plan⟩⟩, -- case0182
  ⟨91, 2, .bounds ⟨GramData.Hexagon.Block015.half0273, GramData.Hexagon.Block015.half0273Geometry, HalfGeometryData.Hexagon.Block015.half0273, HalfGeometryData.Hexagon.Block015.half0273Plan⟩ ⟨GramData.Hexagon.Block015.half0275, GramData.Hexagon.Block015.half0275Geometry, HalfGeometryData.Hexagon.Block015.half0275, HalfGeometryData.Hexagon.Block015.half0275Plan⟩⟩, -- case0183
  ⟨92, 1, .bounds ⟨GramData.Hexagon.Block015.half0276, GramData.Hexagon.Block015.half0276Geometry, HalfGeometryData.Hexagon.Block015.half0276, HalfGeometryData.Hexagon.Block015.half0276Plan⟩ ⟨GramData.Hexagon.Block016.half0277, GramData.Hexagon.Block016.half0277Geometry, HalfGeometryData.Hexagon.Block016.half0277, HalfGeometryData.Hexagon.Block016.half0277Plan⟩⟩, -- case0184
  ⟨92, 2, .bounds ⟨GramData.Hexagon.Block015.half0276, GramData.Hexagon.Block015.half0276Geometry, HalfGeometryData.Hexagon.Block015.half0276, HalfGeometryData.Hexagon.Block015.half0276Plan⟩ ⟨GramData.Hexagon.Block016.half0278, GramData.Hexagon.Block016.half0278Geometry, HalfGeometryData.Hexagon.Block016.half0278, HalfGeometryData.Hexagon.Block016.half0278Plan⟩⟩, -- case0185
  ⟨93, 1, .bounds ⟨GramData.Hexagon.Block016.half0279, GramData.Hexagon.Block016.half0279Geometry, HalfGeometryData.Hexagon.Block016.half0279, HalfGeometryData.Hexagon.Block016.half0279Plan⟩ ⟨GramData.Hexagon.Block016.half0280, GramData.Hexagon.Block016.half0280Geometry, HalfGeometryData.Hexagon.Block016.half0280, HalfGeometryData.Hexagon.Block016.half0280Plan⟩⟩, -- case0186
  ⟨93, 2, .infeasible ⟨GramData.Hexagon.Block016.half0281, GramData.Hexagon.Block016.half0281Geometry, HalfGeometryData.Hexagon.Block016.half0281, HalfGeometryData.Hexagon.Block016.half0281Plan⟩⟩, -- case0187
  ⟨94, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0282⟩, -- case0188
  ⟨94, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0282⟩, -- case0189
  ⟨95, 1, .bounds ⟨GramData.Hexagon.Block016.half0285, GramData.Hexagon.Block016.half0285Geometry, HalfGeometryData.Hexagon.Block016.half0285, HalfGeometryData.Hexagon.Block016.half0285Plan⟩ ⟨GramData.Hexagon.Block016.half0286, GramData.Hexagon.Block016.half0286Geometry, HalfGeometryData.Hexagon.Block016.half0286, HalfGeometryData.Hexagon.Block016.half0286Plan⟩⟩, -- case0190
  ⟨95, 2, .bounds ⟨GramData.Hexagon.Block016.half0285, GramData.Hexagon.Block016.half0285Geometry, HalfGeometryData.Hexagon.Block016.half0285, HalfGeometryData.Hexagon.Block016.half0285Plan⟩ ⟨GramData.Hexagon.Block016.half0287, GramData.Hexagon.Block016.half0287Geometry, HalfGeometryData.Hexagon.Block016.half0287, HalfGeometryData.Hexagon.Block016.half0287Plan⟩⟩ -- case0191
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block015.half0264_check, GramData.Hexagon.Block015.half0264_role_check,
    HalfGeometryData.Hexagon.Block015.half0264_check, HalfGeometryData.Hexagon.Block015.half0264_plan_check,
    GramData.Hexagon.Block015.half0265_check, GramData.Hexagon.Block015.half0265_role_check,
    HalfGeometryData.Hexagon.Block015.half0265_check, HalfGeometryData.Hexagon.Block015.half0265_plan_check,
    GramData.Hexagon.Block015.half0266_check, GramData.Hexagon.Block015.half0266_role_check,
    HalfGeometryData.Hexagon.Block015.half0266_check, HalfGeometryData.Hexagon.Block015.half0266_plan_check,
    GramData.Hexagon.Block015.half0267_check, GramData.Hexagon.Block015.half0267_role_check,
    HalfGeometryData.Hexagon.Block015.half0267_check, HalfGeometryData.Hexagon.Block015.half0267_plan_check,
    GramData.Hexagon.Block015.half0268_check, GramData.Hexagon.Block015.half0268_role_check,
    HalfGeometryData.Hexagon.Block015.half0268_check, HalfGeometryData.Hexagon.Block015.half0268_plan_check,
    GramData.Hexagon.Block015.half0269_check, GramData.Hexagon.Block015.half0269_role_check,
    HalfGeometryData.Hexagon.Block015.half0269_check, HalfGeometryData.Hexagon.Block015.half0269_plan_check,
    GramData.Hexagon.Block015.half0270_check, GramData.Hexagon.Block015.half0270_role_check,
    HalfGeometryData.Hexagon.Block015.half0270_check, HalfGeometryData.Hexagon.Block015.half0270_plan_check,
    GramData.Hexagon.Block015.half0271_check, GramData.Hexagon.Block015.half0271_role_check,
    HalfGeometryData.Hexagon.Block015.half0271_check, HalfGeometryData.Hexagon.Block015.half0271_plan_check,
    GramData.Hexagon.Block015.half0272_check, GramData.Hexagon.Block015.half0272_role_check,
    HalfGeometryData.Hexagon.Block015.half0272_check, HalfGeometryData.Hexagon.Block015.half0272_plan_check,
    GramData.Hexagon.Block015.half0273_check, GramData.Hexagon.Block015.half0273_role_check,
    HalfGeometryData.Hexagon.Block015.half0273_check, HalfGeometryData.Hexagon.Block015.half0273_plan_check,
    GramData.Hexagon.Block015.half0274_check, GramData.Hexagon.Block015.half0274_role_check,
    HalfGeometryData.Hexagon.Block015.half0274_check, HalfGeometryData.Hexagon.Block015.half0274_plan_check,
    GramData.Hexagon.Block015.half0275_check, GramData.Hexagon.Block015.half0275_role_check,
    HalfGeometryData.Hexagon.Block015.half0275_check, HalfGeometryData.Hexagon.Block015.half0275_plan_check,
    GramData.Hexagon.Block015.half0276_check, GramData.Hexagon.Block015.half0276_role_check,
    HalfGeometryData.Hexagon.Block015.half0276_check, HalfGeometryData.Hexagon.Block015.half0276_plan_check,
    GramData.Hexagon.Block016.half0277_check, GramData.Hexagon.Block016.half0277_role_check,
    HalfGeometryData.Hexagon.Block016.half0277_check, HalfGeometryData.Hexagon.Block016.half0277_plan_check,
    GramData.Hexagon.Block016.half0278_check, GramData.Hexagon.Block016.half0278_role_check,
    HalfGeometryData.Hexagon.Block016.half0278_check, HalfGeometryData.Hexagon.Block016.half0278_plan_check,
    GramData.Hexagon.Block016.half0279_check, GramData.Hexagon.Block016.half0279_role_check,
    HalfGeometryData.Hexagon.Block016.half0279_check, HalfGeometryData.Hexagon.Block016.half0279_plan_check,
    GramData.Hexagon.Block016.half0280_check, GramData.Hexagon.Block016.half0280_role_check,
    HalfGeometryData.Hexagon.Block016.half0280_check, HalfGeometryData.Hexagon.Block016.half0280_plan_check,
    GramData.Hexagon.Block016.half0281_check, GramData.Hexagon.Block016.half0281_role_check,
    HalfGeometryData.Hexagon.Block016.half0281_check, HalfGeometryData.Hexagon.Block016.half0281_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0282_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0282_role_check,
    GramData.Hexagon.Block016.half0285_check, GramData.Hexagon.Block016.half0285_role_check,
    HalfGeometryData.Hexagon.Block016.half0285_check, HalfGeometryData.Hexagon.Block016.half0285_plan_check,
    GramData.Hexagon.Block016.half0286_check, GramData.Hexagon.Block016.half0286_role_check,
    HalfGeometryData.Hexagon.Block016.half0286_check, HalfGeometryData.Hexagon.Block016.half0286_plan_check,
    GramData.Hexagon.Block016.half0287_check, GramData.Hexagon.Block016.half0287_role_check,
    HalfGeometryData.Hexagon.Block016.half0287_check, HalfGeometryData.Hexagon.Block016.half0287_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block011
