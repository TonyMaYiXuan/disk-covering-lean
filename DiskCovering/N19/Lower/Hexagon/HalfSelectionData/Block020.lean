module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block028
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block029
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block020
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨160, 1, .bounds ⟨GramData.Block028.half0480, GramData.Block028.half0480Geometry, HalfGeometryData.Block028.half0480, HalfGeometryData.Block028.half0480Plan⟩ ⟨GramData.Block028.half0481, GramData.Block028.half0481Geometry, HalfGeometryData.Block028.half0481, HalfGeometryData.Block028.half0481Plan⟩⟩, -- case0320
  ⟨160, 2, .bounds ⟨GramData.Block028.half0480, GramData.Block028.half0480Geometry, HalfGeometryData.Block028.half0480, HalfGeometryData.Block028.half0480Plan⟩ ⟨GramData.Block028.half0482, GramData.Block028.half0482Geometry, HalfGeometryData.Block028.half0482, HalfGeometryData.Block028.half0482Plan⟩⟩, -- case0321
  ⟨161, 1, .bounds ⟨GramData.Block028.half0483, GramData.Block028.half0483Geometry, HalfGeometryData.Block028.half0483, HalfGeometryData.Block028.half0483Plan⟩ ⟨GramData.Block028.half0484, GramData.Block028.half0484Geometry, HalfGeometryData.Block028.half0484, HalfGeometryData.Block028.half0484Plan⟩⟩, -- case0322
  ⟨161, 2, .bounds ⟨GramData.Block028.half0483, GramData.Block028.half0483Geometry, HalfGeometryData.Block028.half0483, HalfGeometryData.Block028.half0483Plan⟩ ⟨GramData.Block028.half0485, GramData.Block028.half0485Geometry, HalfGeometryData.Block028.half0485, HalfGeometryData.Block028.half0485Plan⟩⟩, -- case0323
  ⟨162, 1, .bounds ⟨GramData.Block028.half0486, GramData.Block028.half0486Geometry, HalfGeometryData.Block028.half0486, HalfGeometryData.Block028.half0486Plan⟩ ⟨GramData.Block028.half0487, GramData.Block028.half0487Geometry, HalfGeometryData.Block028.half0487, HalfGeometryData.Block028.half0487Plan⟩⟩, -- case0324
  ⟨162, 2, .bounds ⟨GramData.Block028.half0486, GramData.Block028.half0486Geometry, HalfGeometryData.Block028.half0486, HalfGeometryData.Block028.half0486Plan⟩ ⟨GramData.Block029.half0488, GramData.Block029.half0488Geometry, HalfGeometryData.Block029.half0488, HalfGeometryData.Block029.half0488Plan⟩⟩, -- case0325
  ⟨163, 1, .bounds ⟨GramData.Block029.half0489, GramData.Block029.half0489Geometry, HalfGeometryData.Block029.half0489, HalfGeometryData.Block029.half0489Plan⟩ ⟨GramData.Block029.half0490, GramData.Block029.half0490Geometry, HalfGeometryData.Block029.half0490, HalfGeometryData.Block029.half0490Plan⟩⟩, -- case0326
  ⟨163, 2, .bounds ⟨GramData.Block029.half0489, GramData.Block029.half0489Geometry, HalfGeometryData.Block029.half0489, HalfGeometryData.Block029.half0489Plan⟩ ⟨GramData.Block029.half0491, GramData.Block029.half0491Geometry, HalfGeometryData.Block029.half0491, HalfGeometryData.Block029.half0491Plan⟩⟩, -- case0327
  ⟨164, 1, .bounds ⟨GramData.Block029.half0492, GramData.Block029.half0492Geometry, HalfGeometryData.Block029.half0492, HalfGeometryData.Block029.half0492Plan⟩ ⟨GramData.Block029.half0493, GramData.Block029.half0493Geometry, HalfGeometryData.Block029.half0493, HalfGeometryData.Block029.half0493Plan⟩⟩, -- case0328
  ⟨164, 2, .bounds ⟨GramData.Block029.half0492, GramData.Block029.half0492Geometry, HalfGeometryData.Block029.half0492, HalfGeometryData.Block029.half0492Plan⟩ ⟨GramData.Block029.half0494, GramData.Block029.half0494Geometry, HalfGeometryData.Block029.half0494, HalfGeometryData.Block029.half0494Plan⟩⟩, -- case0329
  ⟨165, 1, .bounds ⟨GramData.Block029.half0495, GramData.Block029.half0495Geometry, HalfGeometryData.Block029.half0495, HalfGeometryData.Block029.half0495Plan⟩ ⟨GramData.Block029.half0496, GramData.Block029.half0496Geometry, HalfGeometryData.Block029.half0496, HalfGeometryData.Block029.half0496Plan⟩⟩, -- case0330
  ⟨165, 2, .bounds ⟨GramData.Block029.half0495, GramData.Block029.half0495Geometry, HalfGeometryData.Block029.half0495, HalfGeometryData.Block029.half0495Plan⟩ ⟨GramData.Block029.half0497, GramData.Block029.half0497Geometry, HalfGeometryData.Block029.half0497, HalfGeometryData.Block029.half0497Plan⟩⟩, -- case0331
  ⟨166, 1, .bounds ⟨GramData.Block029.half0498, GramData.Block029.half0498Geometry, HalfGeometryData.Block029.half0498, HalfGeometryData.Block029.half0498Plan⟩ ⟨GramData.Block029.half0499, GramData.Block029.half0499Geometry, HalfGeometryData.Block029.half0499, HalfGeometryData.Block029.half0499Plan⟩⟩, -- case0332
  ⟨166, 2, .bounds ⟨GramData.Block029.half0498, GramData.Block029.half0498Geometry, HalfGeometryData.Block029.half0498, HalfGeometryData.Block029.half0498Plan⟩ ⟨GramData.Block029.half0500, GramData.Block029.half0500Geometry, HalfGeometryData.Block029.half0500, HalfGeometryData.Block029.half0500Plan⟩⟩, -- case0333
  ⟨167, 1, .bounds ⟨GramData.Block029.half0501, GramData.Block029.half0501Geometry, HalfGeometryData.Block029.half0501, HalfGeometryData.Block029.half0501Plan⟩ ⟨GramData.Block029.half0502, GramData.Block029.half0502Geometry, HalfGeometryData.Block029.half0502, HalfGeometryData.Block029.half0502Plan⟩⟩, -- case0334
  ⟨167, 2, .bounds ⟨GramData.Block029.half0501, GramData.Block029.half0501Geometry, HalfGeometryData.Block029.half0501, HalfGeometryData.Block029.half0501Plan⟩ ⟨GramData.Block029.half0503, GramData.Block029.half0503Geometry, HalfGeometryData.Block029.half0503, HalfGeometryData.Block029.half0503Plan⟩⟩ -- case0335
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block028.half0480_check, GramData.Block028.half0480_role_check,
    HalfGeometryData.Block028.half0480_check, HalfGeometryData.Block028.half0480_plan_check,
    GramData.Block028.half0481_check, GramData.Block028.half0481_role_check,
    HalfGeometryData.Block028.half0481_check, HalfGeometryData.Block028.half0481_plan_check,
    GramData.Block028.half0482_check, GramData.Block028.half0482_role_check,
    HalfGeometryData.Block028.half0482_check, HalfGeometryData.Block028.half0482_plan_check,
    GramData.Block028.half0483_check, GramData.Block028.half0483_role_check,
    HalfGeometryData.Block028.half0483_check, HalfGeometryData.Block028.half0483_plan_check,
    GramData.Block028.half0484_check, GramData.Block028.half0484_role_check,
    HalfGeometryData.Block028.half0484_check, HalfGeometryData.Block028.half0484_plan_check,
    GramData.Block028.half0485_check, GramData.Block028.half0485_role_check,
    HalfGeometryData.Block028.half0485_check, HalfGeometryData.Block028.half0485_plan_check,
    GramData.Block028.half0486_check, GramData.Block028.half0486_role_check,
    HalfGeometryData.Block028.half0486_check, HalfGeometryData.Block028.half0486_plan_check,
    GramData.Block028.half0487_check, GramData.Block028.half0487_role_check,
    HalfGeometryData.Block028.half0487_check, HalfGeometryData.Block028.half0487_plan_check,
    GramData.Block029.half0488_check, GramData.Block029.half0488_role_check,
    HalfGeometryData.Block029.half0488_check, HalfGeometryData.Block029.half0488_plan_check,
    GramData.Block029.half0489_check, GramData.Block029.half0489_role_check,
    HalfGeometryData.Block029.half0489_check, HalfGeometryData.Block029.half0489_plan_check,
    GramData.Block029.half0490_check, GramData.Block029.half0490_role_check,
    HalfGeometryData.Block029.half0490_check, HalfGeometryData.Block029.half0490_plan_check,
    GramData.Block029.half0491_check, GramData.Block029.half0491_role_check,
    HalfGeometryData.Block029.half0491_check, HalfGeometryData.Block029.half0491_plan_check,
    GramData.Block029.half0492_check, GramData.Block029.half0492_role_check,
    HalfGeometryData.Block029.half0492_check, HalfGeometryData.Block029.half0492_plan_check,
    GramData.Block029.half0493_check, GramData.Block029.half0493_role_check,
    HalfGeometryData.Block029.half0493_check, HalfGeometryData.Block029.half0493_plan_check,
    GramData.Block029.half0494_check, GramData.Block029.half0494_role_check,
    HalfGeometryData.Block029.half0494_check, HalfGeometryData.Block029.half0494_plan_check,
    GramData.Block029.half0495_check, GramData.Block029.half0495_role_check,
    HalfGeometryData.Block029.half0495_check, HalfGeometryData.Block029.half0495_plan_check,
    GramData.Block029.half0496_check, GramData.Block029.half0496_role_check,
    HalfGeometryData.Block029.half0496_check, HalfGeometryData.Block029.half0496_plan_check,
    GramData.Block029.half0497_check, GramData.Block029.half0497_role_check,
    HalfGeometryData.Block029.half0497_check, HalfGeometryData.Block029.half0497_plan_check,
    GramData.Block029.half0498_check, GramData.Block029.half0498_role_check,
    HalfGeometryData.Block029.half0498_check, HalfGeometryData.Block029.half0498_plan_check,
    GramData.Block029.half0499_check, GramData.Block029.half0499_role_check,
    HalfGeometryData.Block029.half0499_check, HalfGeometryData.Block029.half0499_plan_check,
    GramData.Block029.half0500_check, GramData.Block029.half0500_role_check,
    HalfGeometryData.Block029.half0500_check, HalfGeometryData.Block029.half0500_plan_check,
    GramData.Block029.half0501_check, GramData.Block029.half0501_role_check,
    HalfGeometryData.Block029.half0501_check, HalfGeometryData.Block029.half0501_plan_check,
    GramData.Block029.half0502_check, GramData.Block029.half0502_role_check,
    HalfGeometryData.Block029.half0502_check, HalfGeometryData.Block029.half0502_plan_check,
    GramData.Block029.half0503_check, GramData.Block029.half0503_role_check,
    HalfGeometryData.Block029.half0503_check, HalfGeometryData.Block029.half0503_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block020
