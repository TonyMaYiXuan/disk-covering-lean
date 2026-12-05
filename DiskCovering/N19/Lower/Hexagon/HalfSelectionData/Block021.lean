module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block030
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block031
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block021
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨168, 1, .bounds ⟨GramData.Block030.half0504, GramData.Block030.half0504Geometry, HalfGeometryData.Block030.half0504, HalfGeometryData.Block030.half0504Plan⟩ ⟨GramData.Block030.half0505, GramData.Block030.half0505Geometry, HalfGeometryData.Block030.half0505, HalfGeometryData.Block030.half0505Plan⟩⟩, -- case0336
  ⟨168, 2, .bounds ⟨GramData.Block030.half0504, GramData.Block030.half0504Geometry, HalfGeometryData.Block030.half0504, HalfGeometryData.Block030.half0504Plan⟩ ⟨GramData.Block030.half0506, GramData.Block030.half0506Geometry, HalfGeometryData.Block030.half0506, HalfGeometryData.Block030.half0506Plan⟩⟩, -- case0337
  ⟨169, 1, .bounds ⟨GramData.Block030.half0507, GramData.Block030.half0507Geometry, HalfGeometryData.Block030.half0507, HalfGeometryData.Block030.half0507Plan⟩ ⟨GramData.Block030.half0508, GramData.Block030.half0508Geometry, HalfGeometryData.Block030.half0508, HalfGeometryData.Block030.half0508Plan⟩⟩, -- case0338
  ⟨169, 2, .bounds ⟨GramData.Block030.half0507, GramData.Block030.half0507Geometry, HalfGeometryData.Block030.half0507, HalfGeometryData.Block030.half0507Plan⟩ ⟨GramData.Block030.half0509, GramData.Block030.half0509Geometry, HalfGeometryData.Block030.half0509, HalfGeometryData.Block030.half0509Plan⟩⟩, -- case0339
  ⟨170, 1, .bounds ⟨GramData.Block030.half0510, GramData.Block030.half0510Geometry, HalfGeometryData.Block030.half0510, HalfGeometryData.Block030.half0510Plan⟩ ⟨GramData.Block030.half0511, GramData.Block030.half0511Geometry, HalfGeometryData.Block030.half0511, HalfGeometryData.Block030.half0511Plan⟩⟩, -- case0340
  ⟨170, 2, .bounds ⟨GramData.Block030.half0510, GramData.Block030.half0510Geometry, HalfGeometryData.Block030.half0510, HalfGeometryData.Block030.half0510Plan⟩ ⟨GramData.Block030.half0512, GramData.Block030.half0512Geometry, HalfGeometryData.Block030.half0512, HalfGeometryData.Block030.half0512Plan⟩⟩, -- case0341
  ⟨171, 1, .bounds ⟨GramData.Block030.half0513, GramData.Block030.half0513Geometry, HalfGeometryData.Block030.half0513, HalfGeometryData.Block030.half0513Plan⟩ ⟨GramData.Block030.half0514, GramData.Block030.half0514Geometry, HalfGeometryData.Block030.half0514, HalfGeometryData.Block030.half0514Plan⟩⟩, -- case0342
  ⟨171, 2, .bounds ⟨GramData.Block030.half0513, GramData.Block030.half0513Geometry, HalfGeometryData.Block030.half0513, HalfGeometryData.Block030.half0513Plan⟩ ⟨GramData.Block030.half0515, GramData.Block030.half0515Geometry, HalfGeometryData.Block030.half0515, HalfGeometryData.Block030.half0515Plan⟩⟩, -- case0343
  ⟨172, 1, .bounds ⟨GramData.Block030.half0516, GramData.Block030.half0516Geometry, HalfGeometryData.Block030.half0516, HalfGeometryData.Block030.half0516Plan⟩ ⟨GramData.Block030.half0517, GramData.Block030.half0517Geometry, HalfGeometryData.Block030.half0517, HalfGeometryData.Block030.half0517Plan⟩⟩, -- case0344
  ⟨172, 2, .bounds ⟨GramData.Block030.half0516, GramData.Block030.half0516Geometry, HalfGeometryData.Block030.half0516, HalfGeometryData.Block030.half0516Plan⟩ ⟨GramData.Block030.half0518, GramData.Block030.half0518Geometry, HalfGeometryData.Block030.half0518, HalfGeometryData.Block030.half0518Plan⟩⟩, -- case0345
  ⟨173, 1, .bounds ⟨GramData.Block030.half0519, GramData.Block030.half0519Geometry, HalfGeometryData.Block030.half0519, HalfGeometryData.Block030.half0519Plan⟩ ⟨GramData.Block031.half0520, GramData.Block031.half0520Geometry, HalfGeometryData.Block031.half0520, HalfGeometryData.Block031.half0520Plan⟩⟩, -- case0346
  ⟨173, 2, .bounds ⟨GramData.Block030.half0519, GramData.Block030.half0519Geometry, HalfGeometryData.Block030.half0519, HalfGeometryData.Block030.half0519Plan⟩ ⟨GramData.Block031.half0521, GramData.Block031.half0521Geometry, HalfGeometryData.Block031.half0521, HalfGeometryData.Block031.half0521Plan⟩⟩, -- case0347
  ⟨174, 1, .bounds ⟨GramData.Block031.half0522, GramData.Block031.half0522Geometry, HalfGeometryData.Block031.half0522, HalfGeometryData.Block031.half0522Plan⟩ ⟨GramData.Block031.half0523, GramData.Block031.half0523Geometry, HalfGeometryData.Block031.half0523, HalfGeometryData.Block031.half0523Plan⟩⟩, -- case0348
  ⟨174, 2, .bounds ⟨GramData.Block031.half0522, GramData.Block031.half0522Geometry, HalfGeometryData.Block031.half0522, HalfGeometryData.Block031.half0522Plan⟩ ⟨GramData.Block031.half0524, GramData.Block031.half0524Geometry, HalfGeometryData.Block031.half0524, HalfGeometryData.Block031.half0524Plan⟩⟩, -- case0349
  ⟨175, 1, .bounds ⟨GramData.Block031.half0525, GramData.Block031.half0525Geometry, HalfGeometryData.Block031.half0525, HalfGeometryData.Block031.half0525Plan⟩ ⟨GramData.Block031.half0526, GramData.Block031.half0526Geometry, HalfGeometryData.Block031.half0526, HalfGeometryData.Block031.half0526Plan⟩⟩, -- case0350
  ⟨175, 2, .bounds ⟨GramData.Block031.half0525, GramData.Block031.half0525Geometry, HalfGeometryData.Block031.half0525, HalfGeometryData.Block031.half0525Plan⟩ ⟨GramData.Block031.half0527, GramData.Block031.half0527Geometry, HalfGeometryData.Block031.half0527, HalfGeometryData.Block031.half0527Plan⟩⟩ -- case0351
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block030.half0504_check, GramData.Block030.half0504_role_check,
    HalfGeometryData.Block030.half0504_check, HalfGeometryData.Block030.half0504_plan_check,
    GramData.Block030.half0505_check, GramData.Block030.half0505_role_check,
    HalfGeometryData.Block030.half0505_check, HalfGeometryData.Block030.half0505_plan_check,
    GramData.Block030.half0506_check, GramData.Block030.half0506_role_check,
    HalfGeometryData.Block030.half0506_check, HalfGeometryData.Block030.half0506_plan_check,
    GramData.Block030.half0507_check, GramData.Block030.half0507_role_check,
    HalfGeometryData.Block030.half0507_check, HalfGeometryData.Block030.half0507_plan_check,
    GramData.Block030.half0508_check, GramData.Block030.half0508_role_check,
    HalfGeometryData.Block030.half0508_check, HalfGeometryData.Block030.half0508_plan_check,
    GramData.Block030.half0509_check, GramData.Block030.half0509_role_check,
    HalfGeometryData.Block030.half0509_check, HalfGeometryData.Block030.half0509_plan_check,
    GramData.Block030.half0510_check, GramData.Block030.half0510_role_check,
    HalfGeometryData.Block030.half0510_check, HalfGeometryData.Block030.half0510_plan_check,
    GramData.Block030.half0511_check, GramData.Block030.half0511_role_check,
    HalfGeometryData.Block030.half0511_check, HalfGeometryData.Block030.half0511_plan_check,
    GramData.Block030.half0512_check, GramData.Block030.half0512_role_check,
    HalfGeometryData.Block030.half0512_check, HalfGeometryData.Block030.half0512_plan_check,
    GramData.Block030.half0513_check, GramData.Block030.half0513_role_check,
    HalfGeometryData.Block030.half0513_check, HalfGeometryData.Block030.half0513_plan_check,
    GramData.Block030.half0514_check, GramData.Block030.half0514_role_check,
    HalfGeometryData.Block030.half0514_check, HalfGeometryData.Block030.half0514_plan_check,
    GramData.Block030.half0515_check, GramData.Block030.half0515_role_check,
    HalfGeometryData.Block030.half0515_check, HalfGeometryData.Block030.half0515_plan_check,
    GramData.Block030.half0516_check, GramData.Block030.half0516_role_check,
    HalfGeometryData.Block030.half0516_check, HalfGeometryData.Block030.half0516_plan_check,
    GramData.Block030.half0517_check, GramData.Block030.half0517_role_check,
    HalfGeometryData.Block030.half0517_check, HalfGeometryData.Block030.half0517_plan_check,
    GramData.Block030.half0518_check, GramData.Block030.half0518_role_check,
    HalfGeometryData.Block030.half0518_check, HalfGeometryData.Block030.half0518_plan_check,
    GramData.Block030.half0519_check, GramData.Block030.half0519_role_check,
    HalfGeometryData.Block030.half0519_check, HalfGeometryData.Block030.half0519_plan_check,
    GramData.Block031.half0520_check, GramData.Block031.half0520_role_check,
    HalfGeometryData.Block031.half0520_check, HalfGeometryData.Block031.half0520_plan_check,
    GramData.Block031.half0521_check, GramData.Block031.half0521_role_check,
    HalfGeometryData.Block031.half0521_check, HalfGeometryData.Block031.half0521_plan_check,
    GramData.Block031.half0522_check, GramData.Block031.half0522_role_check,
    HalfGeometryData.Block031.half0522_check, HalfGeometryData.Block031.half0522_plan_check,
    GramData.Block031.half0523_check, GramData.Block031.half0523_role_check,
    HalfGeometryData.Block031.half0523_check, HalfGeometryData.Block031.half0523_plan_check,
    GramData.Block031.half0524_check, GramData.Block031.half0524_role_check,
    HalfGeometryData.Block031.half0524_check, HalfGeometryData.Block031.half0524_plan_check,
    GramData.Block031.half0525_check, GramData.Block031.half0525_role_check,
    HalfGeometryData.Block031.half0525_check, HalfGeometryData.Block031.half0525_plan_check,
    GramData.Block031.half0526_check, GramData.Block031.half0526_role_check,
    HalfGeometryData.Block031.half0526_check, HalfGeometryData.Block031.half0526_plan_check,
    GramData.Block031.half0527_check, GramData.Block031.half0527_role_check,
    HalfGeometryData.Block031.half0527_check, HalfGeometryData.Block031.half0527_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block021
