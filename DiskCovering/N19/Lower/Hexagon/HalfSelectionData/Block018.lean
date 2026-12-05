module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block025
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block026
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block018
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨144, 1, .bounds ⟨GramData.Block025.half0432, GramData.Block025.half0432Geometry, HalfGeometryData.Block025.half0432, HalfGeometryData.Block025.half0432Plan⟩ ⟨GramData.Block025.half0433, GramData.Block025.half0433Geometry, HalfGeometryData.Block025.half0433, HalfGeometryData.Block025.half0433Plan⟩⟩, -- case0288
  ⟨144, 2, .bounds ⟨GramData.Block025.half0432, GramData.Block025.half0432Geometry, HalfGeometryData.Block025.half0432, HalfGeometryData.Block025.half0432Plan⟩ ⟨GramData.Block025.half0434, GramData.Block025.half0434Geometry, HalfGeometryData.Block025.half0434, HalfGeometryData.Block025.half0434Plan⟩⟩, -- case0289
  ⟨145, 1, .bounds ⟨GramData.Block025.half0435, GramData.Block025.half0435Geometry, HalfGeometryData.Block025.half0435, HalfGeometryData.Block025.half0435Plan⟩ ⟨GramData.Block025.half0436, GramData.Block025.half0436Geometry, HalfGeometryData.Block025.half0436, HalfGeometryData.Block025.half0436Plan⟩⟩, -- case0290
  ⟨145, 2, .bounds ⟨GramData.Block025.half0435, GramData.Block025.half0435Geometry, HalfGeometryData.Block025.half0435, HalfGeometryData.Block025.half0435Plan⟩ ⟨GramData.Block025.half0437, GramData.Block025.half0437Geometry, HalfGeometryData.Block025.half0437, HalfGeometryData.Block025.half0437Plan⟩⟩, -- case0291
  ⟨146, 1, .bounds ⟨GramData.Block025.half0438, GramData.Block025.half0438Geometry, HalfGeometryData.Block025.half0438, HalfGeometryData.Block025.half0438Plan⟩ ⟨GramData.Block025.half0439, GramData.Block025.half0439Geometry, HalfGeometryData.Block025.half0439, HalfGeometryData.Block025.half0439Plan⟩⟩, -- case0292
  ⟨146, 2, .bounds ⟨GramData.Block025.half0438, GramData.Block025.half0438Geometry, HalfGeometryData.Block025.half0438, HalfGeometryData.Block025.half0438Plan⟩ ⟨GramData.Block026.half0440, GramData.Block026.half0440Geometry, HalfGeometryData.Block026.half0440, HalfGeometryData.Block026.half0440Plan⟩⟩, -- case0293
  ⟨147, 1, .bounds ⟨GramData.Block026.half0441, GramData.Block026.half0441Geometry, HalfGeometryData.Block026.half0441, HalfGeometryData.Block026.half0441Plan⟩ ⟨GramData.Block026.half0442, GramData.Block026.half0442Geometry, HalfGeometryData.Block026.half0442, HalfGeometryData.Block026.half0442Plan⟩⟩, -- case0294
  ⟨147, 2, .bounds ⟨GramData.Block026.half0441, GramData.Block026.half0441Geometry, HalfGeometryData.Block026.half0441, HalfGeometryData.Block026.half0441Plan⟩ ⟨GramData.Block026.half0443, GramData.Block026.half0443Geometry, HalfGeometryData.Block026.half0443, HalfGeometryData.Block026.half0443Plan⟩⟩, -- case0295
  ⟨148, 1, .bounds ⟨GramData.Block026.half0444, GramData.Block026.half0444Geometry, HalfGeometryData.Block026.half0444, HalfGeometryData.Block026.half0444Plan⟩ ⟨GramData.Block026.half0445, GramData.Block026.half0445Geometry, HalfGeometryData.Block026.half0445, HalfGeometryData.Block026.half0445Plan⟩⟩, -- case0296
  ⟨148, 2, .bounds ⟨GramData.Block026.half0444, GramData.Block026.half0444Geometry, HalfGeometryData.Block026.half0444, HalfGeometryData.Block026.half0444Plan⟩ ⟨GramData.Block026.half0446, GramData.Block026.half0446Geometry, HalfGeometryData.Block026.half0446, HalfGeometryData.Block026.half0446Plan⟩⟩, -- case0297
  ⟨149, 1, .bounds ⟨GramData.Block026.half0447, GramData.Block026.half0447Geometry, HalfGeometryData.Block026.half0447, HalfGeometryData.Block026.half0447Plan⟩ ⟨GramData.Block026.half0448, GramData.Block026.half0448Geometry, HalfGeometryData.Block026.half0448, HalfGeometryData.Block026.half0448Plan⟩⟩, -- case0298
  ⟨149, 2, .bounds ⟨GramData.Block026.half0447, GramData.Block026.half0447Geometry, HalfGeometryData.Block026.half0447, HalfGeometryData.Block026.half0447Plan⟩ ⟨GramData.Block026.half0449, GramData.Block026.half0449Geometry, HalfGeometryData.Block026.half0449, HalfGeometryData.Block026.half0449Plan⟩⟩, -- case0299
  ⟨150, 1, .bounds ⟨GramData.Block026.half0450, GramData.Block026.half0450Geometry, HalfGeometryData.Block026.half0450, HalfGeometryData.Block026.half0450Plan⟩ ⟨GramData.Block026.half0451, GramData.Block026.half0451Geometry, HalfGeometryData.Block026.half0451, HalfGeometryData.Block026.half0451Plan⟩⟩, -- case0300
  ⟨150, 2, .bounds ⟨GramData.Block026.half0450, GramData.Block026.half0450Geometry, HalfGeometryData.Block026.half0450, HalfGeometryData.Block026.half0450Plan⟩ ⟨GramData.Block026.half0452, GramData.Block026.half0452Geometry, HalfGeometryData.Block026.half0452, HalfGeometryData.Block026.half0452Plan⟩⟩, -- case0301
  ⟨151, 1, .bounds ⟨GramData.Block026.half0453, GramData.Block026.half0453Geometry, HalfGeometryData.Block026.half0453, HalfGeometryData.Block026.half0453Plan⟩ ⟨GramData.Block026.half0454, GramData.Block026.half0454Geometry, HalfGeometryData.Block026.half0454, HalfGeometryData.Block026.half0454Plan⟩⟩, -- case0302
  ⟨151, 2, .bounds ⟨GramData.Block026.half0453, GramData.Block026.half0453Geometry, HalfGeometryData.Block026.half0453, HalfGeometryData.Block026.half0453Plan⟩ ⟨GramData.Block026.half0455, GramData.Block026.half0455Geometry, HalfGeometryData.Block026.half0455, HalfGeometryData.Block026.half0455Plan⟩⟩ -- case0303
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block025.half0432_check, GramData.Block025.half0432_role_check,
    HalfGeometryData.Block025.half0432_check, HalfGeometryData.Block025.half0432_plan_check,
    GramData.Block025.half0433_check, GramData.Block025.half0433_role_check,
    HalfGeometryData.Block025.half0433_check, HalfGeometryData.Block025.half0433_plan_check,
    GramData.Block025.half0434_check, GramData.Block025.half0434_role_check,
    HalfGeometryData.Block025.half0434_check, HalfGeometryData.Block025.half0434_plan_check,
    GramData.Block025.half0435_check, GramData.Block025.half0435_role_check,
    HalfGeometryData.Block025.half0435_check, HalfGeometryData.Block025.half0435_plan_check,
    GramData.Block025.half0436_check, GramData.Block025.half0436_role_check,
    HalfGeometryData.Block025.half0436_check, HalfGeometryData.Block025.half0436_plan_check,
    GramData.Block025.half0437_check, GramData.Block025.half0437_role_check,
    HalfGeometryData.Block025.half0437_check, HalfGeometryData.Block025.half0437_plan_check,
    GramData.Block025.half0438_check, GramData.Block025.half0438_role_check,
    HalfGeometryData.Block025.half0438_check, HalfGeometryData.Block025.half0438_plan_check,
    GramData.Block025.half0439_check, GramData.Block025.half0439_role_check,
    HalfGeometryData.Block025.half0439_check, HalfGeometryData.Block025.half0439_plan_check,
    GramData.Block026.half0440_check, GramData.Block026.half0440_role_check,
    HalfGeometryData.Block026.half0440_check, HalfGeometryData.Block026.half0440_plan_check,
    GramData.Block026.half0441_check, GramData.Block026.half0441_role_check,
    HalfGeometryData.Block026.half0441_check, HalfGeometryData.Block026.half0441_plan_check,
    GramData.Block026.half0442_check, GramData.Block026.half0442_role_check,
    HalfGeometryData.Block026.half0442_check, HalfGeometryData.Block026.half0442_plan_check,
    GramData.Block026.half0443_check, GramData.Block026.half0443_role_check,
    HalfGeometryData.Block026.half0443_check, HalfGeometryData.Block026.half0443_plan_check,
    GramData.Block026.half0444_check, GramData.Block026.half0444_role_check,
    HalfGeometryData.Block026.half0444_check, HalfGeometryData.Block026.half0444_plan_check,
    GramData.Block026.half0445_check, GramData.Block026.half0445_role_check,
    HalfGeometryData.Block026.half0445_check, HalfGeometryData.Block026.half0445_plan_check,
    GramData.Block026.half0446_check, GramData.Block026.half0446_role_check,
    HalfGeometryData.Block026.half0446_check, HalfGeometryData.Block026.half0446_plan_check,
    GramData.Block026.half0447_check, GramData.Block026.half0447_role_check,
    HalfGeometryData.Block026.half0447_check, HalfGeometryData.Block026.half0447_plan_check,
    GramData.Block026.half0448_check, GramData.Block026.half0448_role_check,
    HalfGeometryData.Block026.half0448_check, HalfGeometryData.Block026.half0448_plan_check,
    GramData.Block026.half0449_check, GramData.Block026.half0449_role_check,
    HalfGeometryData.Block026.half0449_check, HalfGeometryData.Block026.half0449_plan_check,
    GramData.Block026.half0450_check, GramData.Block026.half0450_role_check,
    HalfGeometryData.Block026.half0450_check, HalfGeometryData.Block026.half0450_plan_check,
    GramData.Block026.half0451_check, GramData.Block026.half0451_role_check,
    HalfGeometryData.Block026.half0451_check, HalfGeometryData.Block026.half0451_plan_check,
    GramData.Block026.half0452_check, GramData.Block026.half0452_role_check,
    HalfGeometryData.Block026.half0452_check, HalfGeometryData.Block026.half0452_plan_check,
    GramData.Block026.half0453_check, GramData.Block026.half0453_role_check,
    HalfGeometryData.Block026.half0453_check, HalfGeometryData.Block026.half0453_plan_check,
    GramData.Block026.half0454_check, GramData.Block026.half0454_role_check,
    HalfGeometryData.Block026.half0454_check, HalfGeometryData.Block026.half0454_plan_check,
    GramData.Block026.half0455_check, GramData.Block026.half0455_role_check,
    HalfGeometryData.Block026.half0455_check, HalfGeometryData.Block026.half0455_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block018
