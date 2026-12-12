module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block025
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block026
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block018
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨144, 1, .bounds ⟨GramData.Hexagon.Block025.half0432, GramData.Hexagon.Block025.half0432Geometry, HalfGeometryData.Hexagon.Block025.half0432, HalfGeometryData.Hexagon.Block025.half0432Plan⟩ ⟨GramData.Hexagon.Block025.half0433, GramData.Hexagon.Block025.half0433Geometry, HalfGeometryData.Hexagon.Block025.half0433, HalfGeometryData.Hexagon.Block025.half0433Plan⟩⟩, -- case0288
  ⟨144, 2, .bounds ⟨GramData.Hexagon.Block025.half0432, GramData.Hexagon.Block025.half0432Geometry, HalfGeometryData.Hexagon.Block025.half0432, HalfGeometryData.Hexagon.Block025.half0432Plan⟩ ⟨GramData.Hexagon.Block025.half0434, GramData.Hexagon.Block025.half0434Geometry, HalfGeometryData.Hexagon.Block025.half0434, HalfGeometryData.Hexagon.Block025.half0434Plan⟩⟩, -- case0289
  ⟨145, 1, .bounds ⟨GramData.Hexagon.Block025.half0435, GramData.Hexagon.Block025.half0435Geometry, HalfGeometryData.Hexagon.Block025.half0435, HalfGeometryData.Hexagon.Block025.half0435Plan⟩ ⟨GramData.Hexagon.Block025.half0436, GramData.Hexagon.Block025.half0436Geometry, HalfGeometryData.Hexagon.Block025.half0436, HalfGeometryData.Hexagon.Block025.half0436Plan⟩⟩, -- case0290
  ⟨145, 2, .bounds ⟨GramData.Hexagon.Block025.half0435, GramData.Hexagon.Block025.half0435Geometry, HalfGeometryData.Hexagon.Block025.half0435, HalfGeometryData.Hexagon.Block025.half0435Plan⟩ ⟨GramData.Hexagon.Block025.half0437, GramData.Hexagon.Block025.half0437Geometry, HalfGeometryData.Hexagon.Block025.half0437, HalfGeometryData.Hexagon.Block025.half0437Plan⟩⟩, -- case0291
  ⟨146, 1, .bounds ⟨GramData.Hexagon.Block025.half0438, GramData.Hexagon.Block025.half0438Geometry, HalfGeometryData.Hexagon.Block025.half0438, HalfGeometryData.Hexagon.Block025.half0438Plan⟩ ⟨GramData.Hexagon.Block025.half0439, GramData.Hexagon.Block025.half0439Geometry, HalfGeometryData.Hexagon.Block025.half0439, HalfGeometryData.Hexagon.Block025.half0439Plan⟩⟩, -- case0292
  ⟨146, 2, .bounds ⟨GramData.Hexagon.Block025.half0438, GramData.Hexagon.Block025.half0438Geometry, HalfGeometryData.Hexagon.Block025.half0438, HalfGeometryData.Hexagon.Block025.half0438Plan⟩ ⟨GramData.Hexagon.Block026.half0440, GramData.Hexagon.Block026.half0440Geometry, HalfGeometryData.Hexagon.Block026.half0440, HalfGeometryData.Hexagon.Block026.half0440Plan⟩⟩, -- case0293
  ⟨147, 1, .bounds ⟨GramData.Hexagon.Block026.half0441, GramData.Hexagon.Block026.half0441Geometry, HalfGeometryData.Hexagon.Block026.half0441, HalfGeometryData.Hexagon.Block026.half0441Plan⟩ ⟨GramData.Hexagon.Block026.half0442, GramData.Hexagon.Block026.half0442Geometry, HalfGeometryData.Hexagon.Block026.half0442, HalfGeometryData.Hexagon.Block026.half0442Plan⟩⟩, -- case0294
  ⟨147, 2, .bounds ⟨GramData.Hexagon.Block026.half0441, GramData.Hexagon.Block026.half0441Geometry, HalfGeometryData.Hexagon.Block026.half0441, HalfGeometryData.Hexagon.Block026.half0441Plan⟩ ⟨GramData.Hexagon.Block026.half0443, GramData.Hexagon.Block026.half0443Geometry, HalfGeometryData.Hexagon.Block026.half0443, HalfGeometryData.Hexagon.Block026.half0443Plan⟩⟩, -- case0295
  ⟨148, 1, .bounds ⟨GramData.Hexagon.Block026.half0444, GramData.Hexagon.Block026.half0444Geometry, HalfGeometryData.Hexagon.Block026.half0444, HalfGeometryData.Hexagon.Block026.half0444Plan⟩ ⟨GramData.Hexagon.Block026.half0445, GramData.Hexagon.Block026.half0445Geometry, HalfGeometryData.Hexagon.Block026.half0445, HalfGeometryData.Hexagon.Block026.half0445Plan⟩⟩, -- case0296
  ⟨148, 2, .bounds ⟨GramData.Hexagon.Block026.half0444, GramData.Hexagon.Block026.half0444Geometry, HalfGeometryData.Hexagon.Block026.half0444, HalfGeometryData.Hexagon.Block026.half0444Plan⟩ ⟨GramData.Hexagon.Block026.half0446, GramData.Hexagon.Block026.half0446Geometry, HalfGeometryData.Hexagon.Block026.half0446, HalfGeometryData.Hexagon.Block026.half0446Plan⟩⟩, -- case0297
  ⟨149, 1, .bounds ⟨GramData.Hexagon.Block026.half0447, GramData.Hexagon.Block026.half0447Geometry, HalfGeometryData.Hexagon.Block026.half0447, HalfGeometryData.Hexagon.Block026.half0447Plan⟩ ⟨GramData.Hexagon.Block026.half0448, GramData.Hexagon.Block026.half0448Geometry, HalfGeometryData.Hexagon.Block026.half0448, HalfGeometryData.Hexagon.Block026.half0448Plan⟩⟩, -- case0298
  ⟨149, 2, .bounds ⟨GramData.Hexagon.Block026.half0447, GramData.Hexagon.Block026.half0447Geometry, HalfGeometryData.Hexagon.Block026.half0447, HalfGeometryData.Hexagon.Block026.half0447Plan⟩ ⟨GramData.Hexagon.Block026.half0449, GramData.Hexagon.Block026.half0449Geometry, HalfGeometryData.Hexagon.Block026.half0449, HalfGeometryData.Hexagon.Block026.half0449Plan⟩⟩, -- case0299
  ⟨150, 1, .bounds ⟨GramData.Hexagon.Block026.half0450, GramData.Hexagon.Block026.half0450Geometry, HalfGeometryData.Hexagon.Block026.half0450, HalfGeometryData.Hexagon.Block026.half0450Plan⟩ ⟨GramData.Hexagon.Block026.half0451, GramData.Hexagon.Block026.half0451Geometry, HalfGeometryData.Hexagon.Block026.half0451, HalfGeometryData.Hexagon.Block026.half0451Plan⟩⟩, -- case0300
  ⟨150, 2, .bounds ⟨GramData.Hexagon.Block026.half0450, GramData.Hexagon.Block026.half0450Geometry, HalfGeometryData.Hexagon.Block026.half0450, HalfGeometryData.Hexagon.Block026.half0450Plan⟩ ⟨GramData.Hexagon.Block026.half0452, GramData.Hexagon.Block026.half0452Geometry, HalfGeometryData.Hexagon.Block026.half0452, HalfGeometryData.Hexagon.Block026.half0452Plan⟩⟩, -- case0301
  ⟨151, 1, .bounds ⟨GramData.Hexagon.Block026.half0453, GramData.Hexagon.Block026.half0453Geometry, HalfGeometryData.Hexagon.Block026.half0453, HalfGeometryData.Hexagon.Block026.half0453Plan⟩ ⟨GramData.Hexagon.Block026.half0454, GramData.Hexagon.Block026.half0454Geometry, HalfGeometryData.Hexagon.Block026.half0454, HalfGeometryData.Hexagon.Block026.half0454Plan⟩⟩, -- case0302
  ⟨151, 2, .bounds ⟨GramData.Hexagon.Block026.half0453, GramData.Hexagon.Block026.half0453Geometry, HalfGeometryData.Hexagon.Block026.half0453, HalfGeometryData.Hexagon.Block026.half0453Plan⟩ ⟨GramData.Hexagon.Block026.half0455, GramData.Hexagon.Block026.half0455Geometry, HalfGeometryData.Hexagon.Block026.half0455, HalfGeometryData.Hexagon.Block026.half0455Plan⟩⟩ -- case0303
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block025.half0432_check, GramData.Hexagon.Block025.half0432_role_check,
    HalfGeometryData.Hexagon.Block025.half0432_check, HalfGeometryData.Hexagon.Block025.half0432_plan_check,
    GramData.Hexagon.Block025.half0433_check, GramData.Hexagon.Block025.half0433_role_check,
    HalfGeometryData.Hexagon.Block025.half0433_check, HalfGeometryData.Hexagon.Block025.half0433_plan_check,
    GramData.Hexagon.Block025.half0434_check, GramData.Hexagon.Block025.half0434_role_check,
    HalfGeometryData.Hexagon.Block025.half0434_check, HalfGeometryData.Hexagon.Block025.half0434_plan_check,
    GramData.Hexagon.Block025.half0435_check, GramData.Hexagon.Block025.half0435_role_check,
    HalfGeometryData.Hexagon.Block025.half0435_check, HalfGeometryData.Hexagon.Block025.half0435_plan_check,
    GramData.Hexagon.Block025.half0436_check, GramData.Hexagon.Block025.half0436_role_check,
    HalfGeometryData.Hexagon.Block025.half0436_check, HalfGeometryData.Hexagon.Block025.half0436_plan_check,
    GramData.Hexagon.Block025.half0437_check, GramData.Hexagon.Block025.half0437_role_check,
    HalfGeometryData.Hexagon.Block025.half0437_check, HalfGeometryData.Hexagon.Block025.half0437_plan_check,
    GramData.Hexagon.Block025.half0438_check, GramData.Hexagon.Block025.half0438_role_check,
    HalfGeometryData.Hexagon.Block025.half0438_check, HalfGeometryData.Hexagon.Block025.half0438_plan_check,
    GramData.Hexagon.Block025.half0439_check, GramData.Hexagon.Block025.half0439_role_check,
    HalfGeometryData.Hexagon.Block025.half0439_check, HalfGeometryData.Hexagon.Block025.half0439_plan_check,
    GramData.Hexagon.Block026.half0440_check, GramData.Hexagon.Block026.half0440_role_check,
    HalfGeometryData.Hexagon.Block026.half0440_check, HalfGeometryData.Hexagon.Block026.half0440_plan_check,
    GramData.Hexagon.Block026.half0441_check, GramData.Hexagon.Block026.half0441_role_check,
    HalfGeometryData.Hexagon.Block026.half0441_check, HalfGeometryData.Hexagon.Block026.half0441_plan_check,
    GramData.Hexagon.Block026.half0442_check, GramData.Hexagon.Block026.half0442_role_check,
    HalfGeometryData.Hexagon.Block026.half0442_check, HalfGeometryData.Hexagon.Block026.half0442_plan_check,
    GramData.Hexagon.Block026.half0443_check, GramData.Hexagon.Block026.half0443_role_check,
    HalfGeometryData.Hexagon.Block026.half0443_check, HalfGeometryData.Hexagon.Block026.half0443_plan_check,
    GramData.Hexagon.Block026.half0444_check, GramData.Hexagon.Block026.half0444_role_check,
    HalfGeometryData.Hexagon.Block026.half0444_check, HalfGeometryData.Hexagon.Block026.half0444_plan_check,
    GramData.Hexagon.Block026.half0445_check, GramData.Hexagon.Block026.half0445_role_check,
    HalfGeometryData.Hexagon.Block026.half0445_check, HalfGeometryData.Hexagon.Block026.half0445_plan_check,
    GramData.Hexagon.Block026.half0446_check, GramData.Hexagon.Block026.half0446_role_check,
    HalfGeometryData.Hexagon.Block026.half0446_check, HalfGeometryData.Hexagon.Block026.half0446_plan_check,
    GramData.Hexagon.Block026.half0447_check, GramData.Hexagon.Block026.half0447_role_check,
    HalfGeometryData.Hexagon.Block026.half0447_check, HalfGeometryData.Hexagon.Block026.half0447_plan_check,
    GramData.Hexagon.Block026.half0448_check, GramData.Hexagon.Block026.half0448_role_check,
    HalfGeometryData.Hexagon.Block026.half0448_check, HalfGeometryData.Hexagon.Block026.half0448_plan_check,
    GramData.Hexagon.Block026.half0449_check, GramData.Hexagon.Block026.half0449_role_check,
    HalfGeometryData.Hexagon.Block026.half0449_check, HalfGeometryData.Hexagon.Block026.half0449_plan_check,
    GramData.Hexagon.Block026.half0450_check, GramData.Hexagon.Block026.half0450_role_check,
    HalfGeometryData.Hexagon.Block026.half0450_check, HalfGeometryData.Hexagon.Block026.half0450_plan_check,
    GramData.Hexagon.Block026.half0451_check, GramData.Hexagon.Block026.half0451_role_check,
    HalfGeometryData.Hexagon.Block026.half0451_check, HalfGeometryData.Hexagon.Block026.half0451_plan_check,
    GramData.Hexagon.Block026.half0452_check, GramData.Hexagon.Block026.half0452_role_check,
    HalfGeometryData.Hexagon.Block026.half0452_check, HalfGeometryData.Hexagon.Block026.half0452_plan_check,
    GramData.Hexagon.Block026.half0453_check, GramData.Hexagon.Block026.half0453_role_check,
    HalfGeometryData.Hexagon.Block026.half0453_check, HalfGeometryData.Hexagon.Block026.half0453_plan_check,
    GramData.Hexagon.Block026.half0454_check, GramData.Hexagon.Block026.half0454_role_check,
    HalfGeometryData.Hexagon.Block026.half0454_check, HalfGeometryData.Hexagon.Block026.half0454_plan_check,
    GramData.Hexagon.Block026.half0455_check, GramData.Hexagon.Block026.half0455_role_check,
    HalfGeometryData.Hexagon.Block026.half0455_check, HalfGeometryData.Hexagon.Block026.half0455_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block018
