module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block030
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block031
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block021
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨168, 1, .bounds ⟨GramData.Hexagon.Block030.half0504, GramData.Hexagon.Block030.half0504Geometry, HalfGeometryData.Hexagon.Block030.half0504, HalfGeometryData.Hexagon.Block030.half0504Plan⟩ ⟨GramData.Hexagon.Block030.half0505, GramData.Hexagon.Block030.half0505Geometry, HalfGeometryData.Hexagon.Block030.half0505, HalfGeometryData.Hexagon.Block030.half0505Plan⟩⟩, -- case0336
  ⟨168, 2, .bounds ⟨GramData.Hexagon.Block030.half0504, GramData.Hexagon.Block030.half0504Geometry, HalfGeometryData.Hexagon.Block030.half0504, HalfGeometryData.Hexagon.Block030.half0504Plan⟩ ⟨GramData.Hexagon.Block030.half0506, GramData.Hexagon.Block030.half0506Geometry, HalfGeometryData.Hexagon.Block030.half0506, HalfGeometryData.Hexagon.Block030.half0506Plan⟩⟩, -- case0337
  ⟨169, 1, .bounds ⟨GramData.Hexagon.Block030.half0507, GramData.Hexagon.Block030.half0507Geometry, HalfGeometryData.Hexagon.Block030.half0507, HalfGeometryData.Hexagon.Block030.half0507Plan⟩ ⟨GramData.Hexagon.Block030.half0508, GramData.Hexagon.Block030.half0508Geometry, HalfGeometryData.Hexagon.Block030.half0508, HalfGeometryData.Hexagon.Block030.half0508Plan⟩⟩, -- case0338
  ⟨169, 2, .bounds ⟨GramData.Hexagon.Block030.half0507, GramData.Hexagon.Block030.half0507Geometry, HalfGeometryData.Hexagon.Block030.half0507, HalfGeometryData.Hexagon.Block030.half0507Plan⟩ ⟨GramData.Hexagon.Block030.half0509, GramData.Hexagon.Block030.half0509Geometry, HalfGeometryData.Hexagon.Block030.half0509, HalfGeometryData.Hexagon.Block030.half0509Plan⟩⟩, -- case0339
  ⟨170, 1, .bounds ⟨GramData.Hexagon.Block030.half0510, GramData.Hexagon.Block030.half0510Geometry, HalfGeometryData.Hexagon.Block030.half0510, HalfGeometryData.Hexagon.Block030.half0510Plan⟩ ⟨GramData.Hexagon.Block030.half0511, GramData.Hexagon.Block030.half0511Geometry, HalfGeometryData.Hexagon.Block030.half0511, HalfGeometryData.Hexagon.Block030.half0511Plan⟩⟩, -- case0340
  ⟨170, 2, .bounds ⟨GramData.Hexagon.Block030.half0510, GramData.Hexagon.Block030.half0510Geometry, HalfGeometryData.Hexagon.Block030.half0510, HalfGeometryData.Hexagon.Block030.half0510Plan⟩ ⟨GramData.Hexagon.Block030.half0512, GramData.Hexagon.Block030.half0512Geometry, HalfGeometryData.Hexagon.Block030.half0512, HalfGeometryData.Hexagon.Block030.half0512Plan⟩⟩, -- case0341
  ⟨171, 1, .bounds ⟨GramData.Hexagon.Block030.half0513, GramData.Hexagon.Block030.half0513Geometry, HalfGeometryData.Hexagon.Block030.half0513, HalfGeometryData.Hexagon.Block030.half0513Plan⟩ ⟨GramData.Hexagon.Block030.half0514, GramData.Hexagon.Block030.half0514Geometry, HalfGeometryData.Hexagon.Block030.half0514, HalfGeometryData.Hexagon.Block030.half0514Plan⟩⟩, -- case0342
  ⟨171, 2, .bounds ⟨GramData.Hexagon.Block030.half0513, GramData.Hexagon.Block030.half0513Geometry, HalfGeometryData.Hexagon.Block030.half0513, HalfGeometryData.Hexagon.Block030.half0513Plan⟩ ⟨GramData.Hexagon.Block030.half0515, GramData.Hexagon.Block030.half0515Geometry, HalfGeometryData.Hexagon.Block030.half0515, HalfGeometryData.Hexagon.Block030.half0515Plan⟩⟩, -- case0343
  ⟨172, 1, .bounds ⟨GramData.Hexagon.Block030.half0516, GramData.Hexagon.Block030.half0516Geometry, HalfGeometryData.Hexagon.Block030.half0516, HalfGeometryData.Hexagon.Block030.half0516Plan⟩ ⟨GramData.Hexagon.Block030.half0517, GramData.Hexagon.Block030.half0517Geometry, HalfGeometryData.Hexagon.Block030.half0517, HalfGeometryData.Hexagon.Block030.half0517Plan⟩⟩, -- case0344
  ⟨172, 2, .bounds ⟨GramData.Hexagon.Block030.half0516, GramData.Hexagon.Block030.half0516Geometry, HalfGeometryData.Hexagon.Block030.half0516, HalfGeometryData.Hexagon.Block030.half0516Plan⟩ ⟨GramData.Hexagon.Block030.half0518, GramData.Hexagon.Block030.half0518Geometry, HalfGeometryData.Hexagon.Block030.half0518, HalfGeometryData.Hexagon.Block030.half0518Plan⟩⟩, -- case0345
  ⟨173, 1, .bounds ⟨GramData.Hexagon.Block030.half0519, GramData.Hexagon.Block030.half0519Geometry, HalfGeometryData.Hexagon.Block030.half0519, HalfGeometryData.Hexagon.Block030.half0519Plan⟩ ⟨GramData.Hexagon.Block031.half0520, GramData.Hexagon.Block031.half0520Geometry, HalfGeometryData.Hexagon.Block031.half0520, HalfGeometryData.Hexagon.Block031.half0520Plan⟩⟩, -- case0346
  ⟨173, 2, .bounds ⟨GramData.Hexagon.Block030.half0519, GramData.Hexagon.Block030.half0519Geometry, HalfGeometryData.Hexagon.Block030.half0519, HalfGeometryData.Hexagon.Block030.half0519Plan⟩ ⟨GramData.Hexagon.Block031.half0521, GramData.Hexagon.Block031.half0521Geometry, HalfGeometryData.Hexagon.Block031.half0521, HalfGeometryData.Hexagon.Block031.half0521Plan⟩⟩, -- case0347
  ⟨174, 1, .bounds ⟨GramData.Hexagon.Block031.half0522, GramData.Hexagon.Block031.half0522Geometry, HalfGeometryData.Hexagon.Block031.half0522, HalfGeometryData.Hexagon.Block031.half0522Plan⟩ ⟨GramData.Hexagon.Block031.half0523, GramData.Hexagon.Block031.half0523Geometry, HalfGeometryData.Hexagon.Block031.half0523, HalfGeometryData.Hexagon.Block031.half0523Plan⟩⟩, -- case0348
  ⟨174, 2, .bounds ⟨GramData.Hexagon.Block031.half0522, GramData.Hexagon.Block031.half0522Geometry, HalfGeometryData.Hexagon.Block031.half0522, HalfGeometryData.Hexagon.Block031.half0522Plan⟩ ⟨GramData.Hexagon.Block031.half0524, GramData.Hexagon.Block031.half0524Geometry, HalfGeometryData.Hexagon.Block031.half0524, HalfGeometryData.Hexagon.Block031.half0524Plan⟩⟩, -- case0349
  ⟨175, 1, .bounds ⟨GramData.Hexagon.Block031.half0525, GramData.Hexagon.Block031.half0525Geometry, HalfGeometryData.Hexagon.Block031.half0525, HalfGeometryData.Hexagon.Block031.half0525Plan⟩ ⟨GramData.Hexagon.Block031.half0526, GramData.Hexagon.Block031.half0526Geometry, HalfGeometryData.Hexagon.Block031.half0526, HalfGeometryData.Hexagon.Block031.half0526Plan⟩⟩, -- case0350
  ⟨175, 2, .bounds ⟨GramData.Hexagon.Block031.half0525, GramData.Hexagon.Block031.half0525Geometry, HalfGeometryData.Hexagon.Block031.half0525, HalfGeometryData.Hexagon.Block031.half0525Plan⟩ ⟨GramData.Hexagon.Block031.half0527, GramData.Hexagon.Block031.half0527Geometry, HalfGeometryData.Hexagon.Block031.half0527, HalfGeometryData.Hexagon.Block031.half0527Plan⟩⟩ -- case0351
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block030.half0504_check, GramData.Hexagon.Block030.half0504_role_check,
    HalfGeometryData.Hexagon.Block030.half0504_check, HalfGeometryData.Hexagon.Block030.half0504_plan_check,
    GramData.Hexagon.Block030.half0505_check, GramData.Hexagon.Block030.half0505_role_check,
    HalfGeometryData.Hexagon.Block030.half0505_check, HalfGeometryData.Hexagon.Block030.half0505_plan_check,
    GramData.Hexagon.Block030.half0506_check, GramData.Hexagon.Block030.half0506_role_check,
    HalfGeometryData.Hexagon.Block030.half0506_check, HalfGeometryData.Hexagon.Block030.half0506_plan_check,
    GramData.Hexagon.Block030.half0507_check, GramData.Hexagon.Block030.half0507_role_check,
    HalfGeometryData.Hexagon.Block030.half0507_check, HalfGeometryData.Hexagon.Block030.half0507_plan_check,
    GramData.Hexagon.Block030.half0508_check, GramData.Hexagon.Block030.half0508_role_check,
    HalfGeometryData.Hexagon.Block030.half0508_check, HalfGeometryData.Hexagon.Block030.half0508_plan_check,
    GramData.Hexagon.Block030.half0509_check, GramData.Hexagon.Block030.half0509_role_check,
    HalfGeometryData.Hexagon.Block030.half0509_check, HalfGeometryData.Hexagon.Block030.half0509_plan_check,
    GramData.Hexagon.Block030.half0510_check, GramData.Hexagon.Block030.half0510_role_check,
    HalfGeometryData.Hexagon.Block030.half0510_check, HalfGeometryData.Hexagon.Block030.half0510_plan_check,
    GramData.Hexagon.Block030.half0511_check, GramData.Hexagon.Block030.half0511_role_check,
    HalfGeometryData.Hexagon.Block030.half0511_check, HalfGeometryData.Hexagon.Block030.half0511_plan_check,
    GramData.Hexagon.Block030.half0512_check, GramData.Hexagon.Block030.half0512_role_check,
    HalfGeometryData.Hexagon.Block030.half0512_check, HalfGeometryData.Hexagon.Block030.half0512_plan_check,
    GramData.Hexagon.Block030.half0513_check, GramData.Hexagon.Block030.half0513_role_check,
    HalfGeometryData.Hexagon.Block030.half0513_check, HalfGeometryData.Hexagon.Block030.half0513_plan_check,
    GramData.Hexagon.Block030.half0514_check, GramData.Hexagon.Block030.half0514_role_check,
    HalfGeometryData.Hexagon.Block030.half0514_check, HalfGeometryData.Hexagon.Block030.half0514_plan_check,
    GramData.Hexagon.Block030.half0515_check, GramData.Hexagon.Block030.half0515_role_check,
    HalfGeometryData.Hexagon.Block030.half0515_check, HalfGeometryData.Hexagon.Block030.half0515_plan_check,
    GramData.Hexagon.Block030.half0516_check, GramData.Hexagon.Block030.half0516_role_check,
    HalfGeometryData.Hexagon.Block030.half0516_check, HalfGeometryData.Hexagon.Block030.half0516_plan_check,
    GramData.Hexagon.Block030.half0517_check, GramData.Hexagon.Block030.half0517_role_check,
    HalfGeometryData.Hexagon.Block030.half0517_check, HalfGeometryData.Hexagon.Block030.half0517_plan_check,
    GramData.Hexagon.Block030.half0518_check, GramData.Hexagon.Block030.half0518_role_check,
    HalfGeometryData.Hexagon.Block030.half0518_check, HalfGeometryData.Hexagon.Block030.half0518_plan_check,
    GramData.Hexagon.Block030.half0519_check, GramData.Hexagon.Block030.half0519_role_check,
    HalfGeometryData.Hexagon.Block030.half0519_check, HalfGeometryData.Hexagon.Block030.half0519_plan_check,
    GramData.Hexagon.Block031.half0520_check, GramData.Hexagon.Block031.half0520_role_check,
    HalfGeometryData.Hexagon.Block031.half0520_check, HalfGeometryData.Hexagon.Block031.half0520_plan_check,
    GramData.Hexagon.Block031.half0521_check, GramData.Hexagon.Block031.half0521_role_check,
    HalfGeometryData.Hexagon.Block031.half0521_check, HalfGeometryData.Hexagon.Block031.half0521_plan_check,
    GramData.Hexagon.Block031.half0522_check, GramData.Hexagon.Block031.half0522_role_check,
    HalfGeometryData.Hexagon.Block031.half0522_check, HalfGeometryData.Hexagon.Block031.half0522_plan_check,
    GramData.Hexagon.Block031.half0523_check, GramData.Hexagon.Block031.half0523_role_check,
    HalfGeometryData.Hexagon.Block031.half0523_check, HalfGeometryData.Hexagon.Block031.half0523_plan_check,
    GramData.Hexagon.Block031.half0524_check, GramData.Hexagon.Block031.half0524_role_check,
    HalfGeometryData.Hexagon.Block031.half0524_check, HalfGeometryData.Hexagon.Block031.half0524_plan_check,
    GramData.Hexagon.Block031.half0525_check, GramData.Hexagon.Block031.half0525_role_check,
    HalfGeometryData.Hexagon.Block031.half0525_check, HalfGeometryData.Hexagon.Block031.half0525_plan_check,
    GramData.Hexagon.Block031.half0526_check, GramData.Hexagon.Block031.half0526_role_check,
    HalfGeometryData.Hexagon.Block031.half0526_check, HalfGeometryData.Hexagon.Block031.half0526_plan_check,
    GramData.Hexagon.Block031.half0527_check, GramData.Hexagon.Block031.half0527_role_check,
    HalfGeometryData.Hexagon.Block031.half0527_check, HalfGeometryData.Hexagon.Block031.half0527_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block021
