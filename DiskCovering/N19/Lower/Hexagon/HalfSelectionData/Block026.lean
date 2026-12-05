module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block037
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block038
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block026
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨208, 1, .bounds ⟨GramData.Block037.half0624, GramData.Block037.half0624Geometry, HalfGeometryData.Block037.half0624, HalfGeometryData.Block037.half0624Plan⟩ ⟨GramData.Block037.half0625, GramData.Block037.half0625Geometry, HalfGeometryData.Block037.half0625, HalfGeometryData.Block037.half0625Plan⟩⟩, -- case0416
  ⟨208, 2, .bounds ⟨GramData.Block037.half0624, GramData.Block037.half0624Geometry, HalfGeometryData.Block037.half0624, HalfGeometryData.Block037.half0624Plan⟩ ⟨GramData.Block037.half0626, GramData.Block037.half0626Geometry, HalfGeometryData.Block037.half0626, HalfGeometryData.Block037.half0626Plan⟩⟩, -- case0417
  ⟨209, 1, .bounds ⟨GramData.Block037.half0627, GramData.Block037.half0627Geometry, HalfGeometryData.Block037.half0627, HalfGeometryData.Block037.half0627Plan⟩ ⟨GramData.Block037.half0628, GramData.Block037.half0628Geometry, HalfGeometryData.Block037.half0628, HalfGeometryData.Block037.half0628Plan⟩⟩, -- case0418
  ⟨209, 2, .bounds ⟨GramData.Block037.half0627, GramData.Block037.half0627Geometry, HalfGeometryData.Block037.half0627, HalfGeometryData.Block037.half0627Plan⟩ ⟨GramData.Block037.half0629, GramData.Block037.half0629Geometry, HalfGeometryData.Block037.half0629, HalfGeometryData.Block037.half0629Plan⟩⟩, -- case0419
  ⟨210, 1, .bounds ⟨GramData.Block037.half0630, GramData.Block037.half0630Geometry, HalfGeometryData.Block037.half0630, HalfGeometryData.Block037.half0630Plan⟩ ⟨GramData.Block037.half0631, GramData.Block037.half0631Geometry, HalfGeometryData.Block037.half0631, HalfGeometryData.Block037.half0631Plan⟩⟩, -- case0420
  ⟨210, 2, .bounds ⟨GramData.Block037.half0630, GramData.Block037.half0630Geometry, HalfGeometryData.Block037.half0630, HalfGeometryData.Block037.half0630Plan⟩ ⟨GramData.Block038.half0632, GramData.Block038.half0632Geometry, HalfGeometryData.Block038.half0632, HalfGeometryData.Block038.half0632Plan⟩⟩, -- case0421
  ⟨211, 1, .bounds ⟨GramData.Block038.half0633, GramData.Block038.half0633Geometry, HalfGeometryData.Block038.half0633, HalfGeometryData.Block038.half0633Plan⟩ ⟨GramData.Block038.half0634, GramData.Block038.half0634Geometry, HalfGeometryData.Block038.half0634, HalfGeometryData.Block038.half0634Plan⟩⟩, -- case0422
  ⟨211, 2, .bounds ⟨GramData.Block038.half0633, GramData.Block038.half0633Geometry, HalfGeometryData.Block038.half0633, HalfGeometryData.Block038.half0633Plan⟩ ⟨GramData.Block038.half0635, GramData.Block038.half0635Geometry, HalfGeometryData.Block038.half0635, HalfGeometryData.Block038.half0635Plan⟩⟩, -- case0423
  ⟨212, 1, .bounds ⟨GramData.Block038.half0636, GramData.Block038.half0636Geometry, HalfGeometryData.Block038.half0636, HalfGeometryData.Block038.half0636Plan⟩ ⟨GramData.Block038.half0637, GramData.Block038.half0637Geometry, HalfGeometryData.Block038.half0637, HalfGeometryData.Block038.half0637Plan⟩⟩, -- case0424
  ⟨212, 2, .bounds ⟨GramData.Block038.half0636, GramData.Block038.half0636Geometry, HalfGeometryData.Block038.half0636, HalfGeometryData.Block038.half0636Plan⟩ ⟨GramData.Block038.half0638, GramData.Block038.half0638Geometry, HalfGeometryData.Block038.half0638, HalfGeometryData.Block038.half0638Plan⟩⟩, -- case0425
  ⟨213, 1, .bounds ⟨GramData.Block038.half0639, GramData.Block038.half0639Geometry, HalfGeometryData.Block038.half0639, HalfGeometryData.Block038.half0639Plan⟩ ⟨GramData.Block038.half0640, GramData.Block038.half0640Geometry, HalfGeometryData.Block038.half0640, HalfGeometryData.Block038.half0640Plan⟩⟩, -- case0426
  ⟨213, 2, .bounds ⟨GramData.Block038.half0639, GramData.Block038.half0639Geometry, HalfGeometryData.Block038.half0639, HalfGeometryData.Block038.half0639Plan⟩ ⟨GramData.Block038.half0641, GramData.Block038.half0641Geometry, HalfGeometryData.Block038.half0641, HalfGeometryData.Block038.half0641Plan⟩⟩, -- case0427
  ⟨214, 1, .bounds ⟨GramData.Block038.half0642, GramData.Block038.half0642Geometry, HalfGeometryData.Block038.half0642, HalfGeometryData.Block038.half0642Plan⟩ ⟨GramData.Block038.half0643, GramData.Block038.half0643Geometry, HalfGeometryData.Block038.half0643, HalfGeometryData.Block038.half0643Plan⟩⟩, -- case0428
  ⟨214, 2, .bounds ⟨GramData.Block038.half0642, GramData.Block038.half0642Geometry, HalfGeometryData.Block038.half0642, HalfGeometryData.Block038.half0642Plan⟩ ⟨GramData.Block038.half0644, GramData.Block038.half0644Geometry, HalfGeometryData.Block038.half0644, HalfGeometryData.Block038.half0644Plan⟩⟩, -- case0429
  ⟨215, 1, .bounds ⟨GramData.Block038.half0645, GramData.Block038.half0645Geometry, HalfGeometryData.Block038.half0645, HalfGeometryData.Block038.half0645Plan⟩ ⟨GramData.Block038.half0646, GramData.Block038.half0646Geometry, HalfGeometryData.Block038.half0646, HalfGeometryData.Block038.half0646Plan⟩⟩, -- case0430
  ⟨215, 2, .bounds ⟨GramData.Block038.half0645, GramData.Block038.half0645Geometry, HalfGeometryData.Block038.half0645, HalfGeometryData.Block038.half0645Plan⟩ ⟨GramData.Block038.half0647, GramData.Block038.half0647Geometry, HalfGeometryData.Block038.half0647, HalfGeometryData.Block038.half0647Plan⟩⟩ -- case0431
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block037.half0624_check, GramData.Block037.half0624_role_check,
    HalfGeometryData.Block037.half0624_check, HalfGeometryData.Block037.half0624_plan_check,
    GramData.Block037.half0625_check, GramData.Block037.half0625_role_check,
    HalfGeometryData.Block037.half0625_check, HalfGeometryData.Block037.half0625_plan_check,
    GramData.Block037.half0626_check, GramData.Block037.half0626_role_check,
    HalfGeometryData.Block037.half0626_check, HalfGeometryData.Block037.half0626_plan_check,
    GramData.Block037.half0627_check, GramData.Block037.half0627_role_check,
    HalfGeometryData.Block037.half0627_check, HalfGeometryData.Block037.half0627_plan_check,
    GramData.Block037.half0628_check, GramData.Block037.half0628_role_check,
    HalfGeometryData.Block037.half0628_check, HalfGeometryData.Block037.half0628_plan_check,
    GramData.Block037.half0629_check, GramData.Block037.half0629_role_check,
    HalfGeometryData.Block037.half0629_check, HalfGeometryData.Block037.half0629_plan_check,
    GramData.Block037.half0630_check, GramData.Block037.half0630_role_check,
    HalfGeometryData.Block037.half0630_check, HalfGeometryData.Block037.half0630_plan_check,
    GramData.Block037.half0631_check, GramData.Block037.half0631_role_check,
    HalfGeometryData.Block037.half0631_check, HalfGeometryData.Block037.half0631_plan_check,
    GramData.Block038.half0632_check, GramData.Block038.half0632_role_check,
    HalfGeometryData.Block038.half0632_check, HalfGeometryData.Block038.half0632_plan_check,
    GramData.Block038.half0633_check, GramData.Block038.half0633_role_check,
    HalfGeometryData.Block038.half0633_check, HalfGeometryData.Block038.half0633_plan_check,
    GramData.Block038.half0634_check, GramData.Block038.half0634_role_check,
    HalfGeometryData.Block038.half0634_check, HalfGeometryData.Block038.half0634_plan_check,
    GramData.Block038.half0635_check, GramData.Block038.half0635_role_check,
    HalfGeometryData.Block038.half0635_check, HalfGeometryData.Block038.half0635_plan_check,
    GramData.Block038.half0636_check, GramData.Block038.half0636_role_check,
    HalfGeometryData.Block038.half0636_check, HalfGeometryData.Block038.half0636_plan_check,
    GramData.Block038.half0637_check, GramData.Block038.half0637_role_check,
    HalfGeometryData.Block038.half0637_check, HalfGeometryData.Block038.half0637_plan_check,
    GramData.Block038.half0638_check, GramData.Block038.half0638_role_check,
    HalfGeometryData.Block038.half0638_check, HalfGeometryData.Block038.half0638_plan_check,
    GramData.Block038.half0639_check, GramData.Block038.half0639_role_check,
    HalfGeometryData.Block038.half0639_check, HalfGeometryData.Block038.half0639_plan_check,
    GramData.Block038.half0640_check, GramData.Block038.half0640_role_check,
    HalfGeometryData.Block038.half0640_check, HalfGeometryData.Block038.half0640_plan_check,
    GramData.Block038.half0641_check, GramData.Block038.half0641_role_check,
    HalfGeometryData.Block038.half0641_check, HalfGeometryData.Block038.half0641_plan_check,
    GramData.Block038.half0642_check, GramData.Block038.half0642_role_check,
    HalfGeometryData.Block038.half0642_check, HalfGeometryData.Block038.half0642_plan_check,
    GramData.Block038.half0643_check, GramData.Block038.half0643_role_check,
    HalfGeometryData.Block038.half0643_check, HalfGeometryData.Block038.half0643_plan_check,
    GramData.Block038.half0644_check, GramData.Block038.half0644_role_check,
    HalfGeometryData.Block038.half0644_check, HalfGeometryData.Block038.half0644_plan_check,
    GramData.Block038.half0645_check, GramData.Block038.half0645_role_check,
    HalfGeometryData.Block038.half0645_check, HalfGeometryData.Block038.half0645_plan_check,
    GramData.Block038.half0646_check, GramData.Block038.half0646_role_check,
    HalfGeometryData.Block038.half0646_check, HalfGeometryData.Block038.half0646_plan_check,
    GramData.Block038.half0647_check, GramData.Block038.half0647_role_check,
    HalfGeometryData.Block038.half0647_check, HalfGeometryData.Block038.half0647_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block026
