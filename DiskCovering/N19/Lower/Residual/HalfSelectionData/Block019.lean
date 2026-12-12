module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block027
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block028
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block019
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨152, 1, .bounds ⟨GramData.Hexagon.Block027.half0456, GramData.Hexagon.Block027.half0456Geometry, HalfGeometryData.Hexagon.Block027.half0456, HalfGeometryData.Hexagon.Block027.half0456Plan⟩ ⟨GramData.Hexagon.Block027.half0457, GramData.Hexagon.Block027.half0457Geometry, HalfGeometryData.Hexagon.Block027.half0457, HalfGeometryData.Hexagon.Block027.half0457Plan⟩⟩, -- case0304
  ⟨152, 2, .bounds ⟨GramData.Hexagon.Block027.half0456, GramData.Hexagon.Block027.half0456Geometry, HalfGeometryData.Hexagon.Block027.half0456, HalfGeometryData.Hexagon.Block027.half0456Plan⟩ ⟨GramData.Hexagon.Block027.half0458, GramData.Hexagon.Block027.half0458Geometry, HalfGeometryData.Hexagon.Block027.half0458, HalfGeometryData.Hexagon.Block027.half0458Plan⟩⟩, -- case0305
  ⟨153, 1, .bounds ⟨GramData.Hexagon.Block027.half0459, GramData.Hexagon.Block027.half0459Geometry, HalfGeometryData.Hexagon.Block027.half0459, HalfGeometryData.Hexagon.Block027.half0459Plan⟩ ⟨GramData.Hexagon.Block027.half0460, GramData.Hexagon.Block027.half0460Geometry, HalfGeometryData.Hexagon.Block027.half0460, HalfGeometryData.Hexagon.Block027.half0460Plan⟩⟩, -- case0306
  ⟨153, 2, .bounds ⟨GramData.Hexagon.Block027.half0459, GramData.Hexagon.Block027.half0459Geometry, HalfGeometryData.Hexagon.Block027.half0459, HalfGeometryData.Hexagon.Block027.half0459Plan⟩ ⟨GramData.Hexagon.Block027.half0461, GramData.Hexagon.Block027.half0461Geometry, HalfGeometryData.Hexagon.Block027.half0461, HalfGeometryData.Hexagon.Block027.half0461Plan⟩⟩, -- case0307
  ⟨154, 1, .bounds ⟨GramData.Hexagon.Block027.half0462, GramData.Hexagon.Block027.half0462Geometry, HalfGeometryData.Hexagon.Block027.half0462, HalfGeometryData.Hexagon.Block027.half0462Plan⟩ ⟨GramData.Hexagon.Block027.half0463, GramData.Hexagon.Block027.half0463Geometry, HalfGeometryData.Hexagon.Block027.half0463, HalfGeometryData.Hexagon.Block027.half0463Plan⟩⟩, -- case0308
  ⟨154, 2, .bounds ⟨GramData.Hexagon.Block027.half0462, GramData.Hexagon.Block027.half0462Geometry, HalfGeometryData.Hexagon.Block027.half0462, HalfGeometryData.Hexagon.Block027.half0462Plan⟩ ⟨GramData.Hexagon.Block027.half0464, GramData.Hexagon.Block027.half0464Geometry, HalfGeometryData.Hexagon.Block027.half0464, HalfGeometryData.Hexagon.Block027.half0464Plan⟩⟩, -- case0309
  ⟨155, 1, .bounds ⟨GramData.Hexagon.Block027.half0465, GramData.Hexagon.Block027.half0465Geometry, HalfGeometryData.Hexagon.Block027.half0465, HalfGeometryData.Hexagon.Block027.half0465Plan⟩ ⟨GramData.Hexagon.Block027.half0466, GramData.Hexagon.Block027.half0466Geometry, HalfGeometryData.Hexagon.Block027.half0466, HalfGeometryData.Hexagon.Block027.half0466Plan⟩⟩, -- case0310
  ⟨155, 2, .bounds ⟨GramData.Hexagon.Block027.half0465, GramData.Hexagon.Block027.half0465Geometry, HalfGeometryData.Hexagon.Block027.half0465, HalfGeometryData.Hexagon.Block027.half0465Plan⟩ ⟨GramData.Hexagon.Block027.half0467, GramData.Hexagon.Block027.half0467Geometry, HalfGeometryData.Hexagon.Block027.half0467, HalfGeometryData.Hexagon.Block027.half0467Plan⟩⟩, -- case0311
  ⟨156, 1, .bounds ⟨GramData.Hexagon.Block027.half0468, GramData.Hexagon.Block027.half0468Geometry, HalfGeometryData.Hexagon.Block027.half0468, HalfGeometryData.Hexagon.Block027.half0468Plan⟩ ⟨GramData.Hexagon.Block027.half0469, GramData.Hexagon.Block027.half0469Geometry, HalfGeometryData.Hexagon.Block027.half0469, HalfGeometryData.Hexagon.Block027.half0469Plan⟩⟩, -- case0312
  ⟨156, 2, .bounds ⟨GramData.Hexagon.Block027.half0468, GramData.Hexagon.Block027.half0468Geometry, HalfGeometryData.Hexagon.Block027.half0468, HalfGeometryData.Hexagon.Block027.half0468Plan⟩ ⟨GramData.Hexagon.Block027.half0470, GramData.Hexagon.Block027.half0470Geometry, HalfGeometryData.Hexagon.Block027.half0470, HalfGeometryData.Hexagon.Block027.half0470Plan⟩⟩, -- case0313
  ⟨157, 1, .bounds ⟨GramData.Hexagon.Block027.half0471, GramData.Hexagon.Block027.half0471Geometry, HalfGeometryData.Hexagon.Block027.half0471, HalfGeometryData.Hexagon.Block027.half0471Plan⟩ ⟨GramData.Hexagon.Block028.half0472, GramData.Hexagon.Block028.half0472Geometry, HalfGeometryData.Hexagon.Block028.half0472, HalfGeometryData.Hexagon.Block028.half0472Plan⟩⟩, -- case0314
  ⟨157, 2, .bounds ⟨GramData.Hexagon.Block027.half0471, GramData.Hexagon.Block027.half0471Geometry, HalfGeometryData.Hexagon.Block027.half0471, HalfGeometryData.Hexagon.Block027.half0471Plan⟩ ⟨GramData.Hexagon.Block028.half0473, GramData.Hexagon.Block028.half0473Geometry, HalfGeometryData.Hexagon.Block028.half0473, HalfGeometryData.Hexagon.Block028.half0473Plan⟩⟩, -- case0315
  ⟨158, 1, .bounds ⟨GramData.Hexagon.Block028.half0474, GramData.Hexagon.Block028.half0474Geometry, HalfGeometryData.Hexagon.Block028.half0474, HalfGeometryData.Hexagon.Block028.half0474Plan⟩ ⟨GramData.Hexagon.Block028.half0475, GramData.Hexagon.Block028.half0475Geometry, HalfGeometryData.Hexagon.Block028.half0475, HalfGeometryData.Hexagon.Block028.half0475Plan⟩⟩, -- case0316
  ⟨158, 2, .bounds ⟨GramData.Hexagon.Block028.half0474, GramData.Hexagon.Block028.half0474Geometry, HalfGeometryData.Hexagon.Block028.half0474, HalfGeometryData.Hexagon.Block028.half0474Plan⟩ ⟨GramData.Hexagon.Block028.half0476, GramData.Hexagon.Block028.half0476Geometry, HalfGeometryData.Hexagon.Block028.half0476, HalfGeometryData.Hexagon.Block028.half0476Plan⟩⟩, -- case0317
  ⟨159, 1, .bounds ⟨GramData.Hexagon.Block028.half0477, GramData.Hexagon.Block028.half0477Geometry, HalfGeometryData.Hexagon.Block028.half0477, HalfGeometryData.Hexagon.Block028.half0477Plan⟩ ⟨GramData.Hexagon.Block028.half0478, GramData.Hexagon.Block028.half0478Geometry, HalfGeometryData.Hexagon.Block028.half0478, HalfGeometryData.Hexagon.Block028.half0478Plan⟩⟩, -- case0318
  ⟨159, 2, .bounds ⟨GramData.Hexagon.Block028.half0477, GramData.Hexagon.Block028.half0477Geometry, HalfGeometryData.Hexagon.Block028.half0477, HalfGeometryData.Hexagon.Block028.half0477Plan⟩ ⟨GramData.Hexagon.Block028.half0479, GramData.Hexagon.Block028.half0479Geometry, HalfGeometryData.Hexagon.Block028.half0479, HalfGeometryData.Hexagon.Block028.half0479Plan⟩⟩ -- case0319
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block027.half0456_check, GramData.Hexagon.Block027.half0456_role_check,
    HalfGeometryData.Hexagon.Block027.half0456_check, HalfGeometryData.Hexagon.Block027.half0456_plan_check,
    GramData.Hexagon.Block027.half0457_check, GramData.Hexagon.Block027.half0457_role_check,
    HalfGeometryData.Hexagon.Block027.half0457_check, HalfGeometryData.Hexagon.Block027.half0457_plan_check,
    GramData.Hexagon.Block027.half0458_check, GramData.Hexagon.Block027.half0458_role_check,
    HalfGeometryData.Hexagon.Block027.half0458_check, HalfGeometryData.Hexagon.Block027.half0458_plan_check,
    GramData.Hexagon.Block027.half0459_check, GramData.Hexagon.Block027.half0459_role_check,
    HalfGeometryData.Hexagon.Block027.half0459_check, HalfGeometryData.Hexagon.Block027.half0459_plan_check,
    GramData.Hexagon.Block027.half0460_check, GramData.Hexagon.Block027.half0460_role_check,
    HalfGeometryData.Hexagon.Block027.half0460_check, HalfGeometryData.Hexagon.Block027.half0460_plan_check,
    GramData.Hexagon.Block027.half0461_check, GramData.Hexagon.Block027.half0461_role_check,
    HalfGeometryData.Hexagon.Block027.half0461_check, HalfGeometryData.Hexagon.Block027.half0461_plan_check,
    GramData.Hexagon.Block027.half0462_check, GramData.Hexagon.Block027.half0462_role_check,
    HalfGeometryData.Hexagon.Block027.half0462_check, HalfGeometryData.Hexagon.Block027.half0462_plan_check,
    GramData.Hexagon.Block027.half0463_check, GramData.Hexagon.Block027.half0463_role_check,
    HalfGeometryData.Hexagon.Block027.half0463_check, HalfGeometryData.Hexagon.Block027.half0463_plan_check,
    GramData.Hexagon.Block027.half0464_check, GramData.Hexagon.Block027.half0464_role_check,
    HalfGeometryData.Hexagon.Block027.half0464_check, HalfGeometryData.Hexagon.Block027.half0464_plan_check,
    GramData.Hexagon.Block027.half0465_check, GramData.Hexagon.Block027.half0465_role_check,
    HalfGeometryData.Hexagon.Block027.half0465_check, HalfGeometryData.Hexagon.Block027.half0465_plan_check,
    GramData.Hexagon.Block027.half0466_check, GramData.Hexagon.Block027.half0466_role_check,
    HalfGeometryData.Hexagon.Block027.half0466_check, HalfGeometryData.Hexagon.Block027.half0466_plan_check,
    GramData.Hexagon.Block027.half0467_check, GramData.Hexagon.Block027.half0467_role_check,
    HalfGeometryData.Hexagon.Block027.half0467_check, HalfGeometryData.Hexagon.Block027.half0467_plan_check,
    GramData.Hexagon.Block027.half0468_check, GramData.Hexagon.Block027.half0468_role_check,
    HalfGeometryData.Hexagon.Block027.half0468_check, HalfGeometryData.Hexagon.Block027.half0468_plan_check,
    GramData.Hexagon.Block027.half0469_check, GramData.Hexagon.Block027.half0469_role_check,
    HalfGeometryData.Hexagon.Block027.half0469_check, HalfGeometryData.Hexagon.Block027.half0469_plan_check,
    GramData.Hexagon.Block027.half0470_check, GramData.Hexagon.Block027.half0470_role_check,
    HalfGeometryData.Hexagon.Block027.half0470_check, HalfGeometryData.Hexagon.Block027.half0470_plan_check,
    GramData.Hexagon.Block027.half0471_check, GramData.Hexagon.Block027.half0471_role_check,
    HalfGeometryData.Hexagon.Block027.half0471_check, HalfGeometryData.Hexagon.Block027.half0471_plan_check,
    GramData.Hexagon.Block028.half0472_check, GramData.Hexagon.Block028.half0472_role_check,
    HalfGeometryData.Hexagon.Block028.half0472_check, HalfGeometryData.Hexagon.Block028.half0472_plan_check,
    GramData.Hexagon.Block028.half0473_check, GramData.Hexagon.Block028.half0473_role_check,
    HalfGeometryData.Hexagon.Block028.half0473_check, HalfGeometryData.Hexagon.Block028.half0473_plan_check,
    GramData.Hexagon.Block028.half0474_check, GramData.Hexagon.Block028.half0474_role_check,
    HalfGeometryData.Hexagon.Block028.half0474_check, HalfGeometryData.Hexagon.Block028.half0474_plan_check,
    GramData.Hexagon.Block028.half0475_check, GramData.Hexagon.Block028.half0475_role_check,
    HalfGeometryData.Hexagon.Block028.half0475_check, HalfGeometryData.Hexagon.Block028.half0475_plan_check,
    GramData.Hexagon.Block028.half0476_check, GramData.Hexagon.Block028.half0476_role_check,
    HalfGeometryData.Hexagon.Block028.half0476_check, HalfGeometryData.Hexagon.Block028.half0476_plan_check,
    GramData.Hexagon.Block028.half0477_check, GramData.Hexagon.Block028.half0477_role_check,
    HalfGeometryData.Hexagon.Block028.half0477_check, HalfGeometryData.Hexagon.Block028.half0477_plan_check,
    GramData.Hexagon.Block028.half0478_check, GramData.Hexagon.Block028.half0478_role_check,
    HalfGeometryData.Hexagon.Block028.half0478_check, HalfGeometryData.Hexagon.Block028.half0478_plan_check,
    GramData.Hexagon.Block028.half0479_check, GramData.Hexagon.Block028.half0479_role_check,
    HalfGeometryData.Hexagon.Block028.half0479_check, HalfGeometryData.Hexagon.Block028.half0479_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block019
