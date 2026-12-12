module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block003
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block004
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block005
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block003
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨24, 1, .bounds ⟨GramData.Hexagon.Block003.half0072, GramData.Hexagon.Block003.half0072Geometry, HalfGeometryData.Hexagon.Block003.half0072, HalfGeometryData.Hexagon.Block003.half0072Plan⟩ ⟨GramData.Hexagon.Block004.half0073, GramData.Hexagon.Block004.half0073Geometry, HalfGeometryData.Hexagon.Block004.half0073, HalfGeometryData.Hexagon.Block004.half0073Plan⟩⟩, -- case0048
  ⟨24, 2, .bounds ⟨GramData.Hexagon.Block003.half0072, GramData.Hexagon.Block003.half0072Geometry, HalfGeometryData.Hexagon.Block003.half0072, HalfGeometryData.Hexagon.Block003.half0072Plan⟩ ⟨GramData.Hexagon.Block004.half0074, GramData.Hexagon.Block004.half0074Geometry, HalfGeometryData.Hexagon.Block004.half0074, HalfGeometryData.Hexagon.Block004.half0074Plan⟩⟩, -- case0049
  ⟨25, 1, .bounds ⟨GramData.Hexagon.Block004.half0075, GramData.Hexagon.Block004.half0075Geometry, HalfGeometryData.Hexagon.Block004.half0075, HalfGeometryData.Hexagon.Block004.half0075Plan⟩ ⟨GramData.Hexagon.Block004.half0076, GramData.Hexagon.Block004.half0076Geometry, HalfGeometryData.Hexagon.Block004.half0076, HalfGeometryData.Hexagon.Block004.half0076Plan⟩⟩, -- case0050
  ⟨25, 2, .bounds ⟨GramData.Hexagon.Block004.half0075, GramData.Hexagon.Block004.half0075Geometry, HalfGeometryData.Hexagon.Block004.half0075, HalfGeometryData.Hexagon.Block004.half0075Plan⟩ ⟨GramData.Hexagon.Block004.half0077, GramData.Hexagon.Block004.half0077Geometry, HalfGeometryData.Hexagon.Block004.half0077, HalfGeometryData.Hexagon.Block004.half0077Plan⟩⟩, -- case0051
  ⟨26, 1, .bounds ⟨GramData.Hexagon.Block004.half0078, GramData.Hexagon.Block004.half0078Geometry, HalfGeometryData.Hexagon.Block004.half0078, HalfGeometryData.Hexagon.Block004.half0078Plan⟩ ⟨GramData.Hexagon.Block004.half0079, GramData.Hexagon.Block004.half0079Geometry, HalfGeometryData.Hexagon.Block004.half0079, HalfGeometryData.Hexagon.Block004.half0079Plan⟩⟩, -- case0052
  ⟨26, 2, .bounds ⟨GramData.Hexagon.Block004.half0078, GramData.Hexagon.Block004.half0078Geometry, HalfGeometryData.Hexagon.Block004.half0078, HalfGeometryData.Hexagon.Block004.half0078Plan⟩ ⟨GramData.Hexagon.Block004.half0080, GramData.Hexagon.Block004.half0080Geometry, HalfGeometryData.Hexagon.Block004.half0080, HalfGeometryData.Hexagon.Block004.half0080Plan⟩⟩, -- case0053
  ⟨27, 1, .bounds ⟨GramData.Hexagon.Block004.half0081, GramData.Hexagon.Block004.half0081Geometry, HalfGeometryData.Hexagon.Block004.half0081, HalfGeometryData.Hexagon.Block004.half0081Plan⟩ ⟨GramData.Hexagon.Block004.half0082, GramData.Hexagon.Block004.half0082Geometry, HalfGeometryData.Hexagon.Block004.half0082, HalfGeometryData.Hexagon.Block004.half0082Plan⟩⟩, -- case0054
  ⟨27, 2, .bounds ⟨GramData.Hexagon.Block004.half0081, GramData.Hexagon.Block004.half0081Geometry, HalfGeometryData.Hexagon.Block004.half0081, HalfGeometryData.Hexagon.Block004.half0081Plan⟩ ⟨GramData.Hexagon.Block004.half0083, GramData.Hexagon.Block004.half0083Geometry, HalfGeometryData.Hexagon.Block004.half0083, HalfGeometryData.Hexagon.Block004.half0083Plan⟩⟩, -- case0055
  ⟨28, 1, .bounds ⟨GramData.Hexagon.Block004.half0084, GramData.Hexagon.Block004.half0084Geometry, HalfGeometryData.Hexagon.Block004.half0084, HalfGeometryData.Hexagon.Block004.half0084Plan⟩ ⟨GramData.Hexagon.Block004.half0085, GramData.Hexagon.Block004.half0085Geometry, HalfGeometryData.Hexagon.Block004.half0085, HalfGeometryData.Hexagon.Block004.half0085Plan⟩⟩, -- case0056
  ⟨28, 2, .bounds ⟨GramData.Hexagon.Block004.half0084, GramData.Hexagon.Block004.half0084Geometry, HalfGeometryData.Hexagon.Block004.half0084, HalfGeometryData.Hexagon.Block004.half0084Plan⟩ ⟨GramData.Hexagon.Block004.half0086, GramData.Hexagon.Block004.half0086Geometry, HalfGeometryData.Hexagon.Block004.half0086, HalfGeometryData.Hexagon.Block004.half0086Plan⟩⟩, -- case0057
  ⟨29, 1, .bounds ⟨GramData.Hexagon.Block004.half0087, GramData.Hexagon.Block004.half0087Geometry, HalfGeometryData.Hexagon.Block004.half0087, HalfGeometryData.Hexagon.Block004.half0087Plan⟩ ⟨GramData.Hexagon.Block004.half0088, GramData.Hexagon.Block004.half0088Geometry, HalfGeometryData.Hexagon.Block004.half0088, HalfGeometryData.Hexagon.Block004.half0088Plan⟩⟩, -- case0058
  ⟨29, 2, .bounds ⟨GramData.Hexagon.Block004.half0087, GramData.Hexagon.Block004.half0087Geometry, HalfGeometryData.Hexagon.Block004.half0087, HalfGeometryData.Hexagon.Block004.half0087Plan⟩ ⟨GramData.Hexagon.Block005.half0089, GramData.Hexagon.Block005.half0089Geometry, HalfGeometryData.Hexagon.Block005.half0089, HalfGeometryData.Hexagon.Block005.half0089Plan⟩⟩, -- case0059
  ⟨30, 1, .bounds ⟨GramData.Hexagon.Block005.half0090, GramData.Hexagon.Block005.half0090Geometry, HalfGeometryData.Hexagon.Block005.half0090, HalfGeometryData.Hexagon.Block005.half0090Plan⟩ ⟨GramData.Hexagon.Block005.half0091, GramData.Hexagon.Block005.half0091Geometry, HalfGeometryData.Hexagon.Block005.half0091, HalfGeometryData.Hexagon.Block005.half0091Plan⟩⟩, -- case0060
  ⟨30, 2, .bounds ⟨GramData.Hexagon.Block005.half0090, GramData.Hexagon.Block005.half0090Geometry, HalfGeometryData.Hexagon.Block005.half0090, HalfGeometryData.Hexagon.Block005.half0090Plan⟩ ⟨GramData.Hexagon.Block005.half0092, GramData.Hexagon.Block005.half0092Geometry, HalfGeometryData.Hexagon.Block005.half0092, HalfGeometryData.Hexagon.Block005.half0092Plan⟩⟩, -- case0061
  ⟨31, 1, .bounds ⟨GramData.Hexagon.Block005.half0093, GramData.Hexagon.Block005.half0093Geometry, HalfGeometryData.Hexagon.Block005.half0093, HalfGeometryData.Hexagon.Block005.half0093Plan⟩ ⟨GramData.Hexagon.Block005.half0094, GramData.Hexagon.Block005.half0094Geometry, HalfGeometryData.Hexagon.Block005.half0094, HalfGeometryData.Hexagon.Block005.half0094Plan⟩⟩, -- case0062
  ⟨31, 2, .bounds ⟨GramData.Hexagon.Block005.half0093, GramData.Hexagon.Block005.half0093Geometry, HalfGeometryData.Hexagon.Block005.half0093, HalfGeometryData.Hexagon.Block005.half0093Plan⟩ ⟨GramData.Hexagon.Block005.half0095, GramData.Hexagon.Block005.half0095Geometry, HalfGeometryData.Hexagon.Block005.half0095, HalfGeometryData.Hexagon.Block005.half0095Plan⟩⟩ -- case0063
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block003.half0072_check, GramData.Hexagon.Block003.half0072_role_check,
    HalfGeometryData.Hexagon.Block003.half0072_check, HalfGeometryData.Hexagon.Block003.half0072_plan_check,
    GramData.Hexagon.Block004.half0073_check, GramData.Hexagon.Block004.half0073_role_check,
    HalfGeometryData.Hexagon.Block004.half0073_check, HalfGeometryData.Hexagon.Block004.half0073_plan_check,
    GramData.Hexagon.Block004.half0074_check, GramData.Hexagon.Block004.half0074_role_check,
    HalfGeometryData.Hexagon.Block004.half0074_check, HalfGeometryData.Hexagon.Block004.half0074_plan_check,
    GramData.Hexagon.Block004.half0075_check, GramData.Hexagon.Block004.half0075_role_check,
    HalfGeometryData.Hexagon.Block004.half0075_check, HalfGeometryData.Hexagon.Block004.half0075_plan_check,
    GramData.Hexagon.Block004.half0076_check, GramData.Hexagon.Block004.half0076_role_check,
    HalfGeometryData.Hexagon.Block004.half0076_check, HalfGeometryData.Hexagon.Block004.half0076_plan_check,
    GramData.Hexagon.Block004.half0077_check, GramData.Hexagon.Block004.half0077_role_check,
    HalfGeometryData.Hexagon.Block004.half0077_check, HalfGeometryData.Hexagon.Block004.half0077_plan_check,
    GramData.Hexagon.Block004.half0078_check, GramData.Hexagon.Block004.half0078_role_check,
    HalfGeometryData.Hexagon.Block004.half0078_check, HalfGeometryData.Hexagon.Block004.half0078_plan_check,
    GramData.Hexagon.Block004.half0079_check, GramData.Hexagon.Block004.half0079_role_check,
    HalfGeometryData.Hexagon.Block004.half0079_check, HalfGeometryData.Hexagon.Block004.half0079_plan_check,
    GramData.Hexagon.Block004.half0080_check, GramData.Hexagon.Block004.half0080_role_check,
    HalfGeometryData.Hexagon.Block004.half0080_check, HalfGeometryData.Hexagon.Block004.half0080_plan_check,
    GramData.Hexagon.Block004.half0081_check, GramData.Hexagon.Block004.half0081_role_check,
    HalfGeometryData.Hexagon.Block004.half0081_check, HalfGeometryData.Hexagon.Block004.half0081_plan_check,
    GramData.Hexagon.Block004.half0082_check, GramData.Hexagon.Block004.half0082_role_check,
    HalfGeometryData.Hexagon.Block004.half0082_check, HalfGeometryData.Hexagon.Block004.half0082_plan_check,
    GramData.Hexagon.Block004.half0083_check, GramData.Hexagon.Block004.half0083_role_check,
    HalfGeometryData.Hexagon.Block004.half0083_check, HalfGeometryData.Hexagon.Block004.half0083_plan_check,
    GramData.Hexagon.Block004.half0084_check, GramData.Hexagon.Block004.half0084_role_check,
    HalfGeometryData.Hexagon.Block004.half0084_check, HalfGeometryData.Hexagon.Block004.half0084_plan_check,
    GramData.Hexagon.Block004.half0085_check, GramData.Hexagon.Block004.half0085_role_check,
    HalfGeometryData.Hexagon.Block004.half0085_check, HalfGeometryData.Hexagon.Block004.half0085_plan_check,
    GramData.Hexagon.Block004.half0086_check, GramData.Hexagon.Block004.half0086_role_check,
    HalfGeometryData.Hexagon.Block004.half0086_check, HalfGeometryData.Hexagon.Block004.half0086_plan_check,
    GramData.Hexagon.Block004.half0087_check, GramData.Hexagon.Block004.half0087_role_check,
    HalfGeometryData.Hexagon.Block004.half0087_check, HalfGeometryData.Hexagon.Block004.half0087_plan_check,
    GramData.Hexagon.Block004.half0088_check, GramData.Hexagon.Block004.half0088_role_check,
    HalfGeometryData.Hexagon.Block004.half0088_check, HalfGeometryData.Hexagon.Block004.half0088_plan_check,
    GramData.Hexagon.Block005.half0089_check, GramData.Hexagon.Block005.half0089_role_check,
    HalfGeometryData.Hexagon.Block005.half0089_check, HalfGeometryData.Hexagon.Block005.half0089_plan_check,
    GramData.Hexagon.Block005.half0090_check, GramData.Hexagon.Block005.half0090_role_check,
    HalfGeometryData.Hexagon.Block005.half0090_check, HalfGeometryData.Hexagon.Block005.half0090_plan_check,
    GramData.Hexagon.Block005.half0091_check, GramData.Hexagon.Block005.half0091_role_check,
    HalfGeometryData.Hexagon.Block005.half0091_check, HalfGeometryData.Hexagon.Block005.half0091_plan_check,
    GramData.Hexagon.Block005.half0092_check, GramData.Hexagon.Block005.half0092_role_check,
    HalfGeometryData.Hexagon.Block005.half0092_check, HalfGeometryData.Hexagon.Block005.half0092_plan_check,
    GramData.Hexagon.Block005.half0093_check, GramData.Hexagon.Block005.half0093_role_check,
    HalfGeometryData.Hexagon.Block005.half0093_check, HalfGeometryData.Hexagon.Block005.half0093_plan_check,
    GramData.Hexagon.Block005.half0094_check, GramData.Hexagon.Block005.half0094_role_check,
    HalfGeometryData.Hexagon.Block005.half0094_check, HalfGeometryData.Hexagon.Block005.half0094_plan_check,
    GramData.Hexagon.Block005.half0095_check, GramData.Hexagon.Block005.half0095_role_check,
    HalfGeometryData.Hexagon.Block005.half0095_check, HalfGeometryData.Hexagon.Block005.half0095_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block003
