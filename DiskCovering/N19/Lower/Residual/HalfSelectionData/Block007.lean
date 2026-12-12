module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block009
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block010
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block007
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨56, 1, .bounds ⟨GramData.Hexagon.Block009.half0168, GramData.Hexagon.Block009.half0168Geometry, HalfGeometryData.Hexagon.Block009.half0168, HalfGeometryData.Hexagon.Block009.half0168Plan⟩ ⟨GramData.Hexagon.Block009.half0169, GramData.Hexagon.Block009.half0169Geometry, HalfGeometryData.Hexagon.Block009.half0169, HalfGeometryData.Hexagon.Block009.half0169Plan⟩⟩, -- case0112
  ⟨56, 2, .bounds ⟨GramData.Hexagon.Block009.half0168, GramData.Hexagon.Block009.half0168Geometry, HalfGeometryData.Hexagon.Block009.half0168, HalfGeometryData.Hexagon.Block009.half0168Plan⟩ ⟨GramData.Hexagon.Block009.half0170, GramData.Hexagon.Block009.half0170Geometry, HalfGeometryData.Hexagon.Block009.half0170, HalfGeometryData.Hexagon.Block009.half0170Plan⟩⟩, -- case0113
  ⟨57, 1, .bounds ⟨GramData.Hexagon.Block009.half0171, GramData.Hexagon.Block009.half0171Geometry, HalfGeometryData.Hexagon.Block009.half0171, HalfGeometryData.Hexagon.Block009.half0171Plan⟩ ⟨GramData.Hexagon.Block009.half0172, GramData.Hexagon.Block009.half0172Geometry, HalfGeometryData.Hexagon.Block009.half0172, HalfGeometryData.Hexagon.Block009.half0172Plan⟩⟩, -- case0114
  ⟨57, 2, .bounds ⟨GramData.Hexagon.Block009.half0171, GramData.Hexagon.Block009.half0171Geometry, HalfGeometryData.Hexagon.Block009.half0171, HalfGeometryData.Hexagon.Block009.half0171Plan⟩ ⟨GramData.Hexagon.Block009.half0173, GramData.Hexagon.Block009.half0173Geometry, HalfGeometryData.Hexagon.Block009.half0173, HalfGeometryData.Hexagon.Block009.half0173Plan⟩⟩, -- case0115
  ⟨58, 1, .bounds ⟨GramData.Hexagon.Block009.half0174, GramData.Hexagon.Block009.half0174Geometry, HalfGeometryData.Hexagon.Block009.half0174, HalfGeometryData.Hexagon.Block009.half0174Plan⟩ ⟨GramData.Hexagon.Block009.half0175, GramData.Hexagon.Block009.half0175Geometry, HalfGeometryData.Hexagon.Block009.half0175, HalfGeometryData.Hexagon.Block009.half0175Plan⟩⟩, -- case0116
  ⟨58, 2, .bounds ⟨GramData.Hexagon.Block009.half0174, GramData.Hexagon.Block009.half0174Geometry, HalfGeometryData.Hexagon.Block009.half0174, HalfGeometryData.Hexagon.Block009.half0174Plan⟩ ⟨GramData.Hexagon.Block009.half0176, GramData.Hexagon.Block009.half0176Geometry, HalfGeometryData.Hexagon.Block009.half0176, HalfGeometryData.Hexagon.Block009.half0176Plan⟩⟩, -- case0117
  ⟨59, 1, .bounds ⟨GramData.Hexagon.Block009.half0177, GramData.Hexagon.Block009.half0177Geometry, HalfGeometryData.Hexagon.Block009.half0177, HalfGeometryData.Hexagon.Block009.half0177Plan⟩ ⟨GramData.Hexagon.Block010.half0178, GramData.Hexagon.Block010.half0178Geometry, HalfGeometryData.Hexagon.Block010.half0178, HalfGeometryData.Hexagon.Block010.half0178Plan⟩⟩, -- case0118
  ⟨59, 2, .bounds ⟨GramData.Hexagon.Block009.half0177, GramData.Hexagon.Block009.half0177Geometry, HalfGeometryData.Hexagon.Block009.half0177, HalfGeometryData.Hexagon.Block009.half0177Plan⟩ ⟨GramData.Hexagon.Block010.half0179, GramData.Hexagon.Block010.half0179Geometry, HalfGeometryData.Hexagon.Block010.half0179, HalfGeometryData.Hexagon.Block010.half0179Plan⟩⟩, -- case0119
  ⟨60, 1, .bounds ⟨GramData.Hexagon.Block010.half0180, GramData.Hexagon.Block010.half0180Geometry, HalfGeometryData.Hexagon.Block010.half0180, HalfGeometryData.Hexagon.Block010.half0180Plan⟩ ⟨GramData.Hexagon.Block010.half0181, GramData.Hexagon.Block010.half0181Geometry, HalfGeometryData.Hexagon.Block010.half0181, HalfGeometryData.Hexagon.Block010.half0181Plan⟩⟩, -- case0120
  ⟨60, 2, .bounds ⟨GramData.Hexagon.Block010.half0180, GramData.Hexagon.Block010.half0180Geometry, HalfGeometryData.Hexagon.Block010.half0180, HalfGeometryData.Hexagon.Block010.half0180Plan⟩ ⟨GramData.Hexagon.Block010.half0182, GramData.Hexagon.Block010.half0182Geometry, HalfGeometryData.Hexagon.Block010.half0182, HalfGeometryData.Hexagon.Block010.half0182Plan⟩⟩, -- case0121
  ⟨61, 1, .bounds ⟨GramData.Hexagon.Block010.half0183, GramData.Hexagon.Block010.half0183Geometry, HalfGeometryData.Hexagon.Block010.half0183, HalfGeometryData.Hexagon.Block010.half0183Plan⟩ ⟨GramData.Hexagon.Block010.half0184, GramData.Hexagon.Block010.half0184Geometry, HalfGeometryData.Hexagon.Block010.half0184, HalfGeometryData.Hexagon.Block010.half0184Plan⟩⟩, -- case0122
  ⟨61, 2, .bounds ⟨GramData.Hexagon.Block010.half0183, GramData.Hexagon.Block010.half0183Geometry, HalfGeometryData.Hexagon.Block010.half0183, HalfGeometryData.Hexagon.Block010.half0183Plan⟩ ⟨GramData.Hexagon.Block010.half0185, GramData.Hexagon.Block010.half0185Geometry, HalfGeometryData.Hexagon.Block010.half0185, HalfGeometryData.Hexagon.Block010.half0185Plan⟩⟩, -- case0123
  ⟨62, 1, .bounds ⟨GramData.Hexagon.Block010.half0186, GramData.Hexagon.Block010.half0186Geometry, HalfGeometryData.Hexagon.Block010.half0186, HalfGeometryData.Hexagon.Block010.half0186Plan⟩ ⟨GramData.Hexagon.Block010.half0187, GramData.Hexagon.Block010.half0187Geometry, HalfGeometryData.Hexagon.Block010.half0187, HalfGeometryData.Hexagon.Block010.half0187Plan⟩⟩, -- case0124
  ⟨62, 2, .bounds ⟨GramData.Hexagon.Block010.half0186, GramData.Hexagon.Block010.half0186Geometry, HalfGeometryData.Hexagon.Block010.half0186, HalfGeometryData.Hexagon.Block010.half0186Plan⟩ ⟨GramData.Hexagon.Block010.half0188, GramData.Hexagon.Block010.half0188Geometry, HalfGeometryData.Hexagon.Block010.half0188, HalfGeometryData.Hexagon.Block010.half0188Plan⟩⟩, -- case0125
  ⟨63, 1, .bounds ⟨GramData.Hexagon.Block010.half0189, GramData.Hexagon.Block010.half0189Geometry, HalfGeometryData.Hexagon.Block010.half0189, HalfGeometryData.Hexagon.Block010.half0189Plan⟩ ⟨GramData.Hexagon.Block010.half0190, GramData.Hexagon.Block010.half0190Geometry, HalfGeometryData.Hexagon.Block010.half0190, HalfGeometryData.Hexagon.Block010.half0190Plan⟩⟩, -- case0126
  ⟨63, 2, .bounds ⟨GramData.Hexagon.Block010.half0189, GramData.Hexagon.Block010.half0189Geometry, HalfGeometryData.Hexagon.Block010.half0189, HalfGeometryData.Hexagon.Block010.half0189Plan⟩ ⟨GramData.Hexagon.Block010.half0191, GramData.Hexagon.Block010.half0191Geometry, HalfGeometryData.Hexagon.Block010.half0191, HalfGeometryData.Hexagon.Block010.half0191Plan⟩⟩ -- case0127
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block009.half0168_check, GramData.Hexagon.Block009.half0168_role_check,
    HalfGeometryData.Hexagon.Block009.half0168_check, HalfGeometryData.Hexagon.Block009.half0168_plan_check,
    GramData.Hexagon.Block009.half0169_check, GramData.Hexagon.Block009.half0169_role_check,
    HalfGeometryData.Hexagon.Block009.half0169_check, HalfGeometryData.Hexagon.Block009.half0169_plan_check,
    GramData.Hexagon.Block009.half0170_check, GramData.Hexagon.Block009.half0170_role_check,
    HalfGeometryData.Hexagon.Block009.half0170_check, HalfGeometryData.Hexagon.Block009.half0170_plan_check,
    GramData.Hexagon.Block009.half0171_check, GramData.Hexagon.Block009.half0171_role_check,
    HalfGeometryData.Hexagon.Block009.half0171_check, HalfGeometryData.Hexagon.Block009.half0171_plan_check,
    GramData.Hexagon.Block009.half0172_check, GramData.Hexagon.Block009.half0172_role_check,
    HalfGeometryData.Hexagon.Block009.half0172_check, HalfGeometryData.Hexagon.Block009.half0172_plan_check,
    GramData.Hexagon.Block009.half0173_check, GramData.Hexagon.Block009.half0173_role_check,
    HalfGeometryData.Hexagon.Block009.half0173_check, HalfGeometryData.Hexagon.Block009.half0173_plan_check,
    GramData.Hexagon.Block009.half0174_check, GramData.Hexagon.Block009.half0174_role_check,
    HalfGeometryData.Hexagon.Block009.half0174_check, HalfGeometryData.Hexagon.Block009.half0174_plan_check,
    GramData.Hexagon.Block009.half0175_check, GramData.Hexagon.Block009.half0175_role_check,
    HalfGeometryData.Hexagon.Block009.half0175_check, HalfGeometryData.Hexagon.Block009.half0175_plan_check,
    GramData.Hexagon.Block009.half0176_check, GramData.Hexagon.Block009.half0176_role_check,
    HalfGeometryData.Hexagon.Block009.half0176_check, HalfGeometryData.Hexagon.Block009.half0176_plan_check,
    GramData.Hexagon.Block009.half0177_check, GramData.Hexagon.Block009.half0177_role_check,
    HalfGeometryData.Hexagon.Block009.half0177_check, HalfGeometryData.Hexagon.Block009.half0177_plan_check,
    GramData.Hexagon.Block010.half0178_check, GramData.Hexagon.Block010.half0178_role_check,
    HalfGeometryData.Hexagon.Block010.half0178_check, HalfGeometryData.Hexagon.Block010.half0178_plan_check,
    GramData.Hexagon.Block010.half0179_check, GramData.Hexagon.Block010.half0179_role_check,
    HalfGeometryData.Hexagon.Block010.half0179_check, HalfGeometryData.Hexagon.Block010.half0179_plan_check,
    GramData.Hexagon.Block010.half0180_check, GramData.Hexagon.Block010.half0180_role_check,
    HalfGeometryData.Hexagon.Block010.half0180_check, HalfGeometryData.Hexagon.Block010.half0180_plan_check,
    GramData.Hexagon.Block010.half0181_check, GramData.Hexagon.Block010.half0181_role_check,
    HalfGeometryData.Hexagon.Block010.half0181_check, HalfGeometryData.Hexagon.Block010.half0181_plan_check,
    GramData.Hexagon.Block010.half0182_check, GramData.Hexagon.Block010.half0182_role_check,
    HalfGeometryData.Hexagon.Block010.half0182_check, HalfGeometryData.Hexagon.Block010.half0182_plan_check,
    GramData.Hexagon.Block010.half0183_check, GramData.Hexagon.Block010.half0183_role_check,
    HalfGeometryData.Hexagon.Block010.half0183_check, HalfGeometryData.Hexagon.Block010.half0183_plan_check,
    GramData.Hexagon.Block010.half0184_check, GramData.Hexagon.Block010.half0184_role_check,
    HalfGeometryData.Hexagon.Block010.half0184_check, HalfGeometryData.Hexagon.Block010.half0184_plan_check,
    GramData.Hexagon.Block010.half0185_check, GramData.Hexagon.Block010.half0185_role_check,
    HalfGeometryData.Hexagon.Block010.half0185_check, HalfGeometryData.Hexagon.Block010.half0185_plan_check,
    GramData.Hexagon.Block010.half0186_check, GramData.Hexagon.Block010.half0186_role_check,
    HalfGeometryData.Hexagon.Block010.half0186_check, HalfGeometryData.Hexagon.Block010.half0186_plan_check,
    GramData.Hexagon.Block010.half0187_check, GramData.Hexagon.Block010.half0187_role_check,
    HalfGeometryData.Hexagon.Block010.half0187_check, HalfGeometryData.Hexagon.Block010.half0187_plan_check,
    GramData.Hexagon.Block010.half0188_check, GramData.Hexagon.Block010.half0188_role_check,
    HalfGeometryData.Hexagon.Block010.half0188_check, HalfGeometryData.Hexagon.Block010.half0188_plan_check,
    GramData.Hexagon.Block010.half0189_check, GramData.Hexagon.Block010.half0189_role_check,
    HalfGeometryData.Hexagon.Block010.half0189_check, HalfGeometryData.Hexagon.Block010.half0189_plan_check,
    GramData.Hexagon.Block010.half0190_check, GramData.Hexagon.Block010.half0190_role_check,
    HalfGeometryData.Hexagon.Block010.half0190_check, HalfGeometryData.Hexagon.Block010.half0190_plan_check,
    GramData.Hexagon.Block010.half0191_check, GramData.Hexagon.Block010.half0191_role_check,
    HalfGeometryData.Hexagon.Block010.half0191_check, HalfGeometryData.Hexagon.Block010.half0191_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block007
