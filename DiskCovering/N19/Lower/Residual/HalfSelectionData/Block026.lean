module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block037
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block038
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block026
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨208, 1, .bounds ⟨GramData.Hexagon.Block037.half0624, GramData.Hexagon.Block037.half0624Geometry, HalfGeometryData.Hexagon.Block037.half0624, HalfGeometryData.Hexagon.Block037.half0624Plan⟩ ⟨GramData.Hexagon.Block037.half0625, GramData.Hexagon.Block037.half0625Geometry, HalfGeometryData.Hexagon.Block037.half0625, HalfGeometryData.Hexagon.Block037.half0625Plan⟩⟩, -- case0416
  ⟨208, 2, .bounds ⟨GramData.Hexagon.Block037.half0624, GramData.Hexagon.Block037.half0624Geometry, HalfGeometryData.Hexagon.Block037.half0624, HalfGeometryData.Hexagon.Block037.half0624Plan⟩ ⟨GramData.Hexagon.Block037.half0626, GramData.Hexagon.Block037.half0626Geometry, HalfGeometryData.Hexagon.Block037.half0626, HalfGeometryData.Hexagon.Block037.half0626Plan⟩⟩, -- case0417
  ⟨209, 1, .bounds ⟨GramData.Hexagon.Block037.half0627, GramData.Hexagon.Block037.half0627Geometry, HalfGeometryData.Hexagon.Block037.half0627, HalfGeometryData.Hexagon.Block037.half0627Plan⟩ ⟨GramData.Hexagon.Block037.half0628, GramData.Hexagon.Block037.half0628Geometry, HalfGeometryData.Hexagon.Block037.half0628, HalfGeometryData.Hexagon.Block037.half0628Plan⟩⟩, -- case0418
  ⟨209, 2, .bounds ⟨GramData.Hexagon.Block037.half0627, GramData.Hexagon.Block037.half0627Geometry, HalfGeometryData.Hexagon.Block037.half0627, HalfGeometryData.Hexagon.Block037.half0627Plan⟩ ⟨GramData.Hexagon.Block037.half0629, GramData.Hexagon.Block037.half0629Geometry, HalfGeometryData.Hexagon.Block037.half0629, HalfGeometryData.Hexagon.Block037.half0629Plan⟩⟩, -- case0419
  ⟨210, 1, .bounds ⟨GramData.Hexagon.Block037.half0630, GramData.Hexagon.Block037.half0630Geometry, HalfGeometryData.Hexagon.Block037.half0630, HalfGeometryData.Hexagon.Block037.half0630Plan⟩ ⟨GramData.Hexagon.Block037.half0631, GramData.Hexagon.Block037.half0631Geometry, HalfGeometryData.Hexagon.Block037.half0631, HalfGeometryData.Hexagon.Block037.half0631Plan⟩⟩, -- case0420
  ⟨210, 2, .bounds ⟨GramData.Hexagon.Block037.half0630, GramData.Hexagon.Block037.half0630Geometry, HalfGeometryData.Hexagon.Block037.half0630, HalfGeometryData.Hexagon.Block037.half0630Plan⟩ ⟨GramData.Hexagon.Block038.half0632, GramData.Hexagon.Block038.half0632Geometry, HalfGeometryData.Hexagon.Block038.half0632, HalfGeometryData.Hexagon.Block038.half0632Plan⟩⟩, -- case0421
  ⟨211, 1, .bounds ⟨GramData.Hexagon.Block038.half0633, GramData.Hexagon.Block038.half0633Geometry, HalfGeometryData.Hexagon.Block038.half0633, HalfGeometryData.Hexagon.Block038.half0633Plan⟩ ⟨GramData.Hexagon.Block038.half0634, GramData.Hexagon.Block038.half0634Geometry, HalfGeometryData.Hexagon.Block038.half0634, HalfGeometryData.Hexagon.Block038.half0634Plan⟩⟩, -- case0422
  ⟨211, 2, .bounds ⟨GramData.Hexagon.Block038.half0633, GramData.Hexagon.Block038.half0633Geometry, HalfGeometryData.Hexagon.Block038.half0633, HalfGeometryData.Hexagon.Block038.half0633Plan⟩ ⟨GramData.Hexagon.Block038.half0635, GramData.Hexagon.Block038.half0635Geometry, HalfGeometryData.Hexagon.Block038.half0635, HalfGeometryData.Hexagon.Block038.half0635Plan⟩⟩, -- case0423
  ⟨212, 1, .bounds ⟨GramData.Hexagon.Block038.half0636, GramData.Hexagon.Block038.half0636Geometry, HalfGeometryData.Hexagon.Block038.half0636, HalfGeometryData.Hexagon.Block038.half0636Plan⟩ ⟨GramData.Hexagon.Block038.half0637, GramData.Hexagon.Block038.half0637Geometry, HalfGeometryData.Hexagon.Block038.half0637, HalfGeometryData.Hexagon.Block038.half0637Plan⟩⟩, -- case0424
  ⟨212, 2, .bounds ⟨GramData.Hexagon.Block038.half0636, GramData.Hexagon.Block038.half0636Geometry, HalfGeometryData.Hexagon.Block038.half0636, HalfGeometryData.Hexagon.Block038.half0636Plan⟩ ⟨GramData.Hexagon.Block038.half0638, GramData.Hexagon.Block038.half0638Geometry, HalfGeometryData.Hexagon.Block038.half0638, HalfGeometryData.Hexagon.Block038.half0638Plan⟩⟩, -- case0425
  ⟨213, 1, .bounds ⟨GramData.Hexagon.Block038.half0639, GramData.Hexagon.Block038.half0639Geometry, HalfGeometryData.Hexagon.Block038.half0639, HalfGeometryData.Hexagon.Block038.half0639Plan⟩ ⟨GramData.Hexagon.Block038.half0640, GramData.Hexagon.Block038.half0640Geometry, HalfGeometryData.Hexagon.Block038.half0640, HalfGeometryData.Hexagon.Block038.half0640Plan⟩⟩, -- case0426
  ⟨213, 2, .bounds ⟨GramData.Hexagon.Block038.half0639, GramData.Hexagon.Block038.half0639Geometry, HalfGeometryData.Hexagon.Block038.half0639, HalfGeometryData.Hexagon.Block038.half0639Plan⟩ ⟨GramData.Hexagon.Block038.half0641, GramData.Hexagon.Block038.half0641Geometry, HalfGeometryData.Hexagon.Block038.half0641, HalfGeometryData.Hexagon.Block038.half0641Plan⟩⟩, -- case0427
  ⟨214, 1, .bounds ⟨GramData.Hexagon.Block038.half0642, GramData.Hexagon.Block038.half0642Geometry, HalfGeometryData.Hexagon.Block038.half0642, HalfGeometryData.Hexagon.Block038.half0642Plan⟩ ⟨GramData.Hexagon.Block038.half0643, GramData.Hexagon.Block038.half0643Geometry, HalfGeometryData.Hexagon.Block038.half0643, HalfGeometryData.Hexagon.Block038.half0643Plan⟩⟩, -- case0428
  ⟨214, 2, .bounds ⟨GramData.Hexagon.Block038.half0642, GramData.Hexagon.Block038.half0642Geometry, HalfGeometryData.Hexagon.Block038.half0642, HalfGeometryData.Hexagon.Block038.half0642Plan⟩ ⟨GramData.Hexagon.Block038.half0644, GramData.Hexagon.Block038.half0644Geometry, HalfGeometryData.Hexagon.Block038.half0644, HalfGeometryData.Hexagon.Block038.half0644Plan⟩⟩, -- case0429
  ⟨215, 1, .bounds ⟨GramData.Hexagon.Block038.half0645, GramData.Hexagon.Block038.half0645Geometry, HalfGeometryData.Hexagon.Block038.half0645, HalfGeometryData.Hexagon.Block038.half0645Plan⟩ ⟨GramData.Hexagon.Block038.half0646, GramData.Hexagon.Block038.half0646Geometry, HalfGeometryData.Hexagon.Block038.half0646, HalfGeometryData.Hexagon.Block038.half0646Plan⟩⟩, -- case0430
  ⟨215, 2, .bounds ⟨GramData.Hexagon.Block038.half0645, GramData.Hexagon.Block038.half0645Geometry, HalfGeometryData.Hexagon.Block038.half0645, HalfGeometryData.Hexagon.Block038.half0645Plan⟩ ⟨GramData.Hexagon.Block038.half0647, GramData.Hexagon.Block038.half0647Geometry, HalfGeometryData.Hexagon.Block038.half0647, HalfGeometryData.Hexagon.Block038.half0647Plan⟩⟩ -- case0431
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block037.half0624_check, GramData.Hexagon.Block037.half0624_role_check,
    HalfGeometryData.Hexagon.Block037.half0624_check, HalfGeometryData.Hexagon.Block037.half0624_plan_check,
    GramData.Hexagon.Block037.half0625_check, GramData.Hexagon.Block037.half0625_role_check,
    HalfGeometryData.Hexagon.Block037.half0625_check, HalfGeometryData.Hexagon.Block037.half0625_plan_check,
    GramData.Hexagon.Block037.half0626_check, GramData.Hexagon.Block037.half0626_role_check,
    HalfGeometryData.Hexagon.Block037.half0626_check, HalfGeometryData.Hexagon.Block037.half0626_plan_check,
    GramData.Hexagon.Block037.half0627_check, GramData.Hexagon.Block037.half0627_role_check,
    HalfGeometryData.Hexagon.Block037.half0627_check, HalfGeometryData.Hexagon.Block037.half0627_plan_check,
    GramData.Hexagon.Block037.half0628_check, GramData.Hexagon.Block037.half0628_role_check,
    HalfGeometryData.Hexagon.Block037.half0628_check, HalfGeometryData.Hexagon.Block037.half0628_plan_check,
    GramData.Hexagon.Block037.half0629_check, GramData.Hexagon.Block037.half0629_role_check,
    HalfGeometryData.Hexagon.Block037.half0629_check, HalfGeometryData.Hexagon.Block037.half0629_plan_check,
    GramData.Hexagon.Block037.half0630_check, GramData.Hexagon.Block037.half0630_role_check,
    HalfGeometryData.Hexagon.Block037.half0630_check, HalfGeometryData.Hexagon.Block037.half0630_plan_check,
    GramData.Hexagon.Block037.half0631_check, GramData.Hexagon.Block037.half0631_role_check,
    HalfGeometryData.Hexagon.Block037.half0631_check, HalfGeometryData.Hexagon.Block037.half0631_plan_check,
    GramData.Hexagon.Block038.half0632_check, GramData.Hexagon.Block038.half0632_role_check,
    HalfGeometryData.Hexagon.Block038.half0632_check, HalfGeometryData.Hexagon.Block038.half0632_plan_check,
    GramData.Hexagon.Block038.half0633_check, GramData.Hexagon.Block038.half0633_role_check,
    HalfGeometryData.Hexagon.Block038.half0633_check, HalfGeometryData.Hexagon.Block038.half0633_plan_check,
    GramData.Hexagon.Block038.half0634_check, GramData.Hexagon.Block038.half0634_role_check,
    HalfGeometryData.Hexagon.Block038.half0634_check, HalfGeometryData.Hexagon.Block038.half0634_plan_check,
    GramData.Hexagon.Block038.half0635_check, GramData.Hexagon.Block038.half0635_role_check,
    HalfGeometryData.Hexagon.Block038.half0635_check, HalfGeometryData.Hexagon.Block038.half0635_plan_check,
    GramData.Hexagon.Block038.half0636_check, GramData.Hexagon.Block038.half0636_role_check,
    HalfGeometryData.Hexagon.Block038.half0636_check, HalfGeometryData.Hexagon.Block038.half0636_plan_check,
    GramData.Hexagon.Block038.half0637_check, GramData.Hexagon.Block038.half0637_role_check,
    HalfGeometryData.Hexagon.Block038.half0637_check, HalfGeometryData.Hexagon.Block038.half0637_plan_check,
    GramData.Hexagon.Block038.half0638_check, GramData.Hexagon.Block038.half0638_role_check,
    HalfGeometryData.Hexagon.Block038.half0638_check, HalfGeometryData.Hexagon.Block038.half0638_plan_check,
    GramData.Hexagon.Block038.half0639_check, GramData.Hexagon.Block038.half0639_role_check,
    HalfGeometryData.Hexagon.Block038.half0639_check, HalfGeometryData.Hexagon.Block038.half0639_plan_check,
    GramData.Hexagon.Block038.half0640_check, GramData.Hexagon.Block038.half0640_role_check,
    HalfGeometryData.Hexagon.Block038.half0640_check, HalfGeometryData.Hexagon.Block038.half0640_plan_check,
    GramData.Hexagon.Block038.half0641_check, GramData.Hexagon.Block038.half0641_role_check,
    HalfGeometryData.Hexagon.Block038.half0641_check, HalfGeometryData.Hexagon.Block038.half0641_plan_check,
    GramData.Hexagon.Block038.half0642_check, GramData.Hexagon.Block038.half0642_role_check,
    HalfGeometryData.Hexagon.Block038.half0642_check, HalfGeometryData.Hexagon.Block038.half0642_plan_check,
    GramData.Hexagon.Block038.half0643_check, GramData.Hexagon.Block038.half0643_role_check,
    HalfGeometryData.Hexagon.Block038.half0643_check, HalfGeometryData.Hexagon.Block038.half0643_plan_check,
    GramData.Hexagon.Block038.half0644_check, GramData.Hexagon.Block038.half0644_role_check,
    HalfGeometryData.Hexagon.Block038.half0644_check, HalfGeometryData.Hexagon.Block038.half0644_plan_check,
    GramData.Hexagon.Block038.half0645_check, GramData.Hexagon.Block038.half0645_role_check,
    HalfGeometryData.Hexagon.Block038.half0645_check, HalfGeometryData.Hexagon.Block038.half0645_plan_check,
    GramData.Hexagon.Block038.half0646_check, GramData.Hexagon.Block038.half0646_role_check,
    HalfGeometryData.Hexagon.Block038.half0646_check, HalfGeometryData.Hexagon.Block038.half0646_plan_check,
    GramData.Hexagon.Block038.half0647_check, GramData.Hexagon.Block038.half0647_role_check,
    HalfGeometryData.Hexagon.Block038.half0647_check, HalfGeometryData.Hexagon.Block038.half0647_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block026
