module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block006
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block007
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block008
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block005
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨40, 1, .bounds ⟨GramData.Hexagon.Block006.half0120, GramData.Hexagon.Block006.half0120Geometry, HalfGeometryData.Hexagon.Block006.half0120, HalfGeometryData.Hexagon.Block006.half0120Plan⟩ ⟨GramData.Hexagon.Block006.half0121, GramData.Hexagon.Block006.half0121Geometry, HalfGeometryData.Hexagon.Block006.half0121, HalfGeometryData.Hexagon.Block006.half0121Plan⟩⟩, -- case0080
  ⟨40, 2, .bounds ⟨GramData.Hexagon.Block006.half0120, GramData.Hexagon.Block006.half0120Geometry, HalfGeometryData.Hexagon.Block006.half0120, HalfGeometryData.Hexagon.Block006.half0120Plan⟩ ⟨GramData.Hexagon.Block006.half0122, GramData.Hexagon.Block006.half0122Geometry, HalfGeometryData.Hexagon.Block006.half0122, HalfGeometryData.Hexagon.Block006.half0122Plan⟩⟩, -- case0081
  ⟨41, 1, .bounds ⟨GramData.Hexagon.Block006.half0123, GramData.Hexagon.Block006.half0123Geometry, HalfGeometryData.Hexagon.Block006.half0123, HalfGeometryData.Hexagon.Block006.half0123Plan⟩ ⟨GramData.Hexagon.Block007.half0124, GramData.Hexagon.Block007.half0124Geometry, HalfGeometryData.Hexagon.Block007.half0124, HalfGeometryData.Hexagon.Block007.half0124Plan⟩⟩, -- case0082
  ⟨41, 2, .bounds ⟨GramData.Hexagon.Block006.half0123, GramData.Hexagon.Block006.half0123Geometry, HalfGeometryData.Hexagon.Block006.half0123, HalfGeometryData.Hexagon.Block006.half0123Plan⟩ ⟨GramData.Hexagon.Block007.half0125, GramData.Hexagon.Block007.half0125Geometry, HalfGeometryData.Hexagon.Block007.half0125, HalfGeometryData.Hexagon.Block007.half0125Plan⟩⟩, -- case0083
  ⟨42, 1, .bounds ⟨GramData.Hexagon.Block007.half0126, GramData.Hexagon.Block007.half0126Geometry, HalfGeometryData.Hexagon.Block007.half0126, HalfGeometryData.Hexagon.Block007.half0126Plan⟩ ⟨GramData.Hexagon.Block007.half0127, GramData.Hexagon.Block007.half0127Geometry, HalfGeometryData.Hexagon.Block007.half0127, HalfGeometryData.Hexagon.Block007.half0127Plan⟩⟩, -- case0084
  ⟨42, 2, .bounds ⟨GramData.Hexagon.Block007.half0126, GramData.Hexagon.Block007.half0126Geometry, HalfGeometryData.Hexagon.Block007.half0126, HalfGeometryData.Hexagon.Block007.half0126Plan⟩ ⟨GramData.Hexagon.Block007.half0128, GramData.Hexagon.Block007.half0128Geometry, HalfGeometryData.Hexagon.Block007.half0128, HalfGeometryData.Hexagon.Block007.half0128Plan⟩⟩, -- case0085
  ⟨43, 1, .bounds ⟨GramData.Hexagon.Block007.half0129, GramData.Hexagon.Block007.half0129Geometry, HalfGeometryData.Hexagon.Block007.half0129, HalfGeometryData.Hexagon.Block007.half0129Plan⟩ ⟨GramData.Hexagon.Block007.half0130, GramData.Hexagon.Block007.half0130Geometry, HalfGeometryData.Hexagon.Block007.half0130, HalfGeometryData.Hexagon.Block007.half0130Plan⟩⟩, -- case0086
  ⟨43, 2, .bounds ⟨GramData.Hexagon.Block007.half0129, GramData.Hexagon.Block007.half0129Geometry, HalfGeometryData.Hexagon.Block007.half0129, HalfGeometryData.Hexagon.Block007.half0129Plan⟩ ⟨GramData.Hexagon.Block007.half0131, GramData.Hexagon.Block007.half0131Geometry, HalfGeometryData.Hexagon.Block007.half0131, HalfGeometryData.Hexagon.Block007.half0131Plan⟩⟩, -- case0087
  ⟨44, 1, .bounds ⟨GramData.Hexagon.Block007.half0132, GramData.Hexagon.Block007.half0132Geometry, HalfGeometryData.Hexagon.Block007.half0132, HalfGeometryData.Hexagon.Block007.half0132Plan⟩ ⟨GramData.Hexagon.Block007.half0133, GramData.Hexagon.Block007.half0133Geometry, HalfGeometryData.Hexagon.Block007.half0133, HalfGeometryData.Hexagon.Block007.half0133Plan⟩⟩, -- case0088
  ⟨44, 2, .bounds ⟨GramData.Hexagon.Block007.half0132, GramData.Hexagon.Block007.half0132Geometry, HalfGeometryData.Hexagon.Block007.half0132, HalfGeometryData.Hexagon.Block007.half0132Plan⟩ ⟨GramData.Hexagon.Block007.half0134, GramData.Hexagon.Block007.half0134Geometry, HalfGeometryData.Hexagon.Block007.half0134, HalfGeometryData.Hexagon.Block007.half0134Plan⟩⟩, -- case0089
  ⟨45, 1, .bounds ⟨GramData.Hexagon.Block007.half0135, GramData.Hexagon.Block007.half0135Geometry, HalfGeometryData.Hexagon.Block007.half0135, HalfGeometryData.Hexagon.Block007.half0135Plan⟩ ⟨GramData.Hexagon.Block007.half0136, GramData.Hexagon.Block007.half0136Geometry, HalfGeometryData.Hexagon.Block007.half0136, HalfGeometryData.Hexagon.Block007.half0136Plan⟩⟩, -- case0090
  ⟨45, 2, .bounds ⟨GramData.Hexagon.Block007.half0135, GramData.Hexagon.Block007.half0135Geometry, HalfGeometryData.Hexagon.Block007.half0135, HalfGeometryData.Hexagon.Block007.half0135Plan⟩ ⟨GramData.Hexagon.Block007.half0137, GramData.Hexagon.Block007.half0137Geometry, HalfGeometryData.Hexagon.Block007.half0137, HalfGeometryData.Hexagon.Block007.half0137Plan⟩⟩, -- case0091
  ⟨46, 1, .bounds ⟨GramData.Hexagon.Block007.half0138, GramData.Hexagon.Block007.half0138Geometry, HalfGeometryData.Hexagon.Block007.half0138, HalfGeometryData.Hexagon.Block007.half0138Plan⟩ ⟨GramData.Hexagon.Block007.half0139, GramData.Hexagon.Block007.half0139Geometry, HalfGeometryData.Hexagon.Block007.half0139, HalfGeometryData.Hexagon.Block007.half0139Plan⟩⟩, -- case0092
  ⟨46, 2, .bounds ⟨GramData.Hexagon.Block007.half0138, GramData.Hexagon.Block007.half0138Geometry, HalfGeometryData.Hexagon.Block007.half0138, HalfGeometryData.Hexagon.Block007.half0138Plan⟩ ⟨GramData.Hexagon.Block008.half0140, GramData.Hexagon.Block008.half0140Geometry, HalfGeometryData.Hexagon.Block008.half0140, HalfGeometryData.Hexagon.Block008.half0140Plan⟩⟩, -- case0093
  ⟨47, 1, .bounds ⟨GramData.Hexagon.Block008.half0141, GramData.Hexagon.Block008.half0141Geometry, HalfGeometryData.Hexagon.Block008.half0141, HalfGeometryData.Hexagon.Block008.half0141Plan⟩ ⟨GramData.Hexagon.Block008.half0142, GramData.Hexagon.Block008.half0142Geometry, HalfGeometryData.Hexagon.Block008.half0142, HalfGeometryData.Hexagon.Block008.half0142Plan⟩⟩, -- case0094
  ⟨47, 2, .bounds ⟨GramData.Hexagon.Block008.half0141, GramData.Hexagon.Block008.half0141Geometry, HalfGeometryData.Hexagon.Block008.half0141, HalfGeometryData.Hexagon.Block008.half0141Plan⟩ ⟨GramData.Hexagon.Block008.half0143, GramData.Hexagon.Block008.half0143Geometry, HalfGeometryData.Hexagon.Block008.half0143, HalfGeometryData.Hexagon.Block008.half0143Plan⟩⟩ -- case0095
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block006.half0120_check, GramData.Hexagon.Block006.half0120_role_check,
    HalfGeometryData.Hexagon.Block006.half0120_check, HalfGeometryData.Hexagon.Block006.half0120_plan_check,
    GramData.Hexagon.Block006.half0121_check, GramData.Hexagon.Block006.half0121_role_check,
    HalfGeometryData.Hexagon.Block006.half0121_check, HalfGeometryData.Hexagon.Block006.half0121_plan_check,
    GramData.Hexagon.Block006.half0122_check, GramData.Hexagon.Block006.half0122_role_check,
    HalfGeometryData.Hexagon.Block006.half0122_check, HalfGeometryData.Hexagon.Block006.half0122_plan_check,
    GramData.Hexagon.Block006.half0123_check, GramData.Hexagon.Block006.half0123_role_check,
    HalfGeometryData.Hexagon.Block006.half0123_check, HalfGeometryData.Hexagon.Block006.half0123_plan_check,
    GramData.Hexagon.Block007.half0124_check, GramData.Hexagon.Block007.half0124_role_check,
    HalfGeometryData.Hexagon.Block007.half0124_check, HalfGeometryData.Hexagon.Block007.half0124_plan_check,
    GramData.Hexagon.Block007.half0125_check, GramData.Hexagon.Block007.half0125_role_check,
    HalfGeometryData.Hexagon.Block007.half0125_check, HalfGeometryData.Hexagon.Block007.half0125_plan_check,
    GramData.Hexagon.Block007.half0126_check, GramData.Hexagon.Block007.half0126_role_check,
    HalfGeometryData.Hexagon.Block007.half0126_check, HalfGeometryData.Hexagon.Block007.half0126_plan_check,
    GramData.Hexagon.Block007.half0127_check, GramData.Hexagon.Block007.half0127_role_check,
    HalfGeometryData.Hexagon.Block007.half0127_check, HalfGeometryData.Hexagon.Block007.half0127_plan_check,
    GramData.Hexagon.Block007.half0128_check, GramData.Hexagon.Block007.half0128_role_check,
    HalfGeometryData.Hexagon.Block007.half0128_check, HalfGeometryData.Hexagon.Block007.half0128_plan_check,
    GramData.Hexagon.Block007.half0129_check, GramData.Hexagon.Block007.half0129_role_check,
    HalfGeometryData.Hexagon.Block007.half0129_check, HalfGeometryData.Hexagon.Block007.half0129_plan_check,
    GramData.Hexagon.Block007.half0130_check, GramData.Hexagon.Block007.half0130_role_check,
    HalfGeometryData.Hexagon.Block007.half0130_check, HalfGeometryData.Hexagon.Block007.half0130_plan_check,
    GramData.Hexagon.Block007.half0131_check, GramData.Hexagon.Block007.half0131_role_check,
    HalfGeometryData.Hexagon.Block007.half0131_check, HalfGeometryData.Hexagon.Block007.half0131_plan_check,
    GramData.Hexagon.Block007.half0132_check, GramData.Hexagon.Block007.half0132_role_check,
    HalfGeometryData.Hexagon.Block007.half0132_check, HalfGeometryData.Hexagon.Block007.half0132_plan_check,
    GramData.Hexagon.Block007.half0133_check, GramData.Hexagon.Block007.half0133_role_check,
    HalfGeometryData.Hexagon.Block007.half0133_check, HalfGeometryData.Hexagon.Block007.half0133_plan_check,
    GramData.Hexagon.Block007.half0134_check, GramData.Hexagon.Block007.half0134_role_check,
    HalfGeometryData.Hexagon.Block007.half0134_check, HalfGeometryData.Hexagon.Block007.half0134_plan_check,
    GramData.Hexagon.Block007.half0135_check, GramData.Hexagon.Block007.half0135_role_check,
    HalfGeometryData.Hexagon.Block007.half0135_check, HalfGeometryData.Hexagon.Block007.half0135_plan_check,
    GramData.Hexagon.Block007.half0136_check, GramData.Hexagon.Block007.half0136_role_check,
    HalfGeometryData.Hexagon.Block007.half0136_check, HalfGeometryData.Hexagon.Block007.half0136_plan_check,
    GramData.Hexagon.Block007.half0137_check, GramData.Hexagon.Block007.half0137_role_check,
    HalfGeometryData.Hexagon.Block007.half0137_check, HalfGeometryData.Hexagon.Block007.half0137_plan_check,
    GramData.Hexagon.Block007.half0138_check, GramData.Hexagon.Block007.half0138_role_check,
    HalfGeometryData.Hexagon.Block007.half0138_check, HalfGeometryData.Hexagon.Block007.half0138_plan_check,
    GramData.Hexagon.Block007.half0139_check, GramData.Hexagon.Block007.half0139_role_check,
    HalfGeometryData.Hexagon.Block007.half0139_check, HalfGeometryData.Hexagon.Block007.half0139_plan_check,
    GramData.Hexagon.Block008.half0140_check, GramData.Hexagon.Block008.half0140_role_check,
    HalfGeometryData.Hexagon.Block008.half0140_check, HalfGeometryData.Hexagon.Block008.half0140_plan_check,
    GramData.Hexagon.Block008.half0141_check, GramData.Hexagon.Block008.half0141_role_check,
    HalfGeometryData.Hexagon.Block008.half0141_check, HalfGeometryData.Hexagon.Block008.half0141_plan_check,
    GramData.Hexagon.Block008.half0142_check, GramData.Hexagon.Block008.half0142_role_check,
    HalfGeometryData.Hexagon.Block008.half0142_check, HalfGeometryData.Hexagon.Block008.half0142_plan_check,
    GramData.Hexagon.Block008.half0143_check, GramData.Hexagon.Block008.half0143_role_check,
    HalfGeometryData.Hexagon.Block008.half0143_check, HalfGeometryData.Hexagon.Block008.half0143_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block005
