module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block016
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block016
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block016
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fdkc4m 1 -6366q1 1 @8,1 v9hke @4,1 2zlydj wlqwh 4zurg3 -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @e,2 @m,l -c20bsk 1 bbk7xd \
@m,3 6366q0 @4,2 3bk0c3 @4,1 58e17e 0 1h282i 8f2ivb 1 e8gosr @m,5 @14,4 @q,2 -bbk7xe @m,3 @4,1 @m,3 -9aneb6 1 dof7ge @m,r -eqhd19 1 7ialb7 @1u,6 n2z3e \
@4,1 1f4el8 0 21ruxb 442acf 1 g0o3jt @18,9 @q,2 -7ialb8 @m,3 @4,1 @m,3 @1u,c @m,i -dyovli 1 8v0mlm @1y,5 @4,1 rshfs @4,1 1cq1ag 0 2geg56 5lobuo 1 fk6c8w \
@e,6 @14,3 @q,2 -8v0mln @m,3 @4,1 @m,3 -aji7hy 1 cqqrtm @32,7 @m,k @1u,4 @3o,5 1evgj5 @4,1 2rufvn 0 2f77l4 @1u,4 @32,8 @18,4 @m,2 @4,1 @m,3 @3o,c @m,i \
@5i,d 2wy7p7 @5i,l @m,1 @18,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0277 : Certificate := decoded.getD 0 defaultCertificate
def half0277Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0278 : Certificate := decoded.getD 1 defaultCertificate
def half0278Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0279 : Certificate := decoded.getD 2 defaultCertificate
def half0279Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0280 : Certificate := decoded.getD 3 defaultCertificate
def half0280Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0281 : Certificate := decoded.getD 4 defaultCertificate
def half0281Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0285 : Certificate := decoded.getD 5 defaultCertificate
def half0285Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0286 : Certificate := decoded.getD 6 defaultCertificate
def half0286Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0287 : Certificate := decoded.getD 7 defaultCertificate
def half0287Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0288 : Certificate := decoded.getD 8 defaultCertificate
def half0288Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0289 : Certificate := decoded.getD 9 defaultCertificate
def half0289Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0290 : Certificate := decoded.getD 10 defaultCertificate
def half0290Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0291 : Certificate := decoded.getD 11 defaultCertificate
def half0291Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0292 : Certificate := decoded.getD 12 defaultCertificate
def half0292Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0293 : Certificate := decoded.getD 13 defaultCertificate
def half0293Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0294 : Certificate := decoded.getD 14 defaultCertificate
def half0294Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0295 : Certificate := decoded.getD 15 defaultCertificate
def half0295Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block016.half0277, GramData.Block016.half0277Geometry, half0277, half0277Plan⟩,
  ⟨GramData.Block016.half0278, GramData.Block016.half0278Geometry, half0278, half0278Plan⟩,
  ⟨GramData.Block016.half0279, GramData.Block016.half0279Geometry, half0279, half0279Plan⟩,
  ⟨GramData.Block016.half0280, GramData.Block016.half0280Geometry, half0280, half0280Plan⟩,
  ⟨GramData.Block016.half0281, GramData.Block016.half0281Geometry, half0281, half0281Plan⟩,
  ⟨GramData.Block016.half0285, GramData.Block016.half0285Geometry, half0285, half0285Plan⟩,
  ⟨GramData.Block016.half0286, GramData.Block016.half0286Geometry, half0286, half0286Plan⟩,
  ⟨GramData.Block016.half0287, GramData.Block016.half0287Geometry, half0287, half0287Plan⟩,
  ⟨GramData.Block016.half0288, GramData.Block016.half0288Geometry, half0288, half0288Plan⟩,
  ⟨GramData.Block016.half0289, GramData.Block016.half0289Geometry, half0289, half0289Plan⟩,
  ⟨GramData.Block016.half0290, GramData.Block016.half0290Geometry, half0290, half0290Plan⟩,
  ⟨GramData.Block016.half0291, GramData.Block016.half0291Geometry, half0291, half0291Plan⟩,
  ⟨GramData.Block016.half0292, GramData.Block016.half0292Geometry, half0292, half0292Plan⟩,
  ⟨GramData.Block016.half0293, GramData.Block016.half0293Geometry, half0293, half0293Plan⟩,
  ⟨GramData.Block016.half0294, GramData.Block016.half0294Geometry, half0294, half0294Plan⟩,
  ⟨GramData.Block016.half0295, GramData.Block016.half0295Geometry, half0295, half0295Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0277_checked : Entry.check
    ⟨GramData.Block016.half0277, GramData.Block016.half0277Geometry, half0277, half0277Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0277_check : check GramData.Block016.half0277 GramData.Block016.half0277Geometry half0277 = true :=
  (Bool.and_eq_true_iff.mp half0277_checked).1
theorem half0277_plan_check : HalfRowSemantics.check GramData.Block016.half0277.rows
    GramData.Block016.half0277Geometry HalfCapacityData.lines half0277Plan = true :=
  (Bool.and_eq_true_iff.mp half0277_checked).2

private theorem half0278_checked : Entry.check
    ⟨GramData.Block016.half0278, GramData.Block016.half0278Geometry, half0278, half0278Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0278_check : check GramData.Block016.half0278 GramData.Block016.half0278Geometry half0278 = true :=
  (Bool.and_eq_true_iff.mp half0278_checked).1
theorem half0278_plan_check : HalfRowSemantics.check GramData.Block016.half0278.rows
    GramData.Block016.half0278Geometry HalfCapacityData.lines half0278Plan = true :=
  (Bool.and_eq_true_iff.mp half0278_checked).2

private theorem half0279_checked : Entry.check
    ⟨GramData.Block016.half0279, GramData.Block016.half0279Geometry, half0279, half0279Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0279_check : check GramData.Block016.half0279 GramData.Block016.half0279Geometry half0279 = true :=
  (Bool.and_eq_true_iff.mp half0279_checked).1
theorem half0279_plan_check : HalfRowSemantics.check GramData.Block016.half0279.rows
    GramData.Block016.half0279Geometry HalfCapacityData.lines half0279Plan = true :=
  (Bool.and_eq_true_iff.mp half0279_checked).2

private theorem half0280_checked : Entry.check
    ⟨GramData.Block016.half0280, GramData.Block016.half0280Geometry, half0280, half0280Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0280_check : check GramData.Block016.half0280 GramData.Block016.half0280Geometry half0280 = true :=
  (Bool.and_eq_true_iff.mp half0280_checked).1
theorem half0280_plan_check : HalfRowSemantics.check GramData.Block016.half0280.rows
    GramData.Block016.half0280Geometry HalfCapacityData.lines half0280Plan = true :=
  (Bool.and_eq_true_iff.mp half0280_checked).2

private theorem half0281_checked : Entry.check
    ⟨GramData.Block016.half0281, GramData.Block016.half0281Geometry, half0281, half0281Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0281_check : check GramData.Block016.half0281 GramData.Block016.half0281Geometry half0281 = true :=
  (Bool.and_eq_true_iff.mp half0281_checked).1
theorem half0281_plan_check : HalfRowSemantics.check GramData.Block016.half0281.rows
    GramData.Block016.half0281Geometry HalfCapacityData.lines half0281Plan = true :=
  (Bool.and_eq_true_iff.mp half0281_checked).2

private theorem half0285_checked : Entry.check
    ⟨GramData.Block016.half0285, GramData.Block016.half0285Geometry, half0285, half0285Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0285_check : check GramData.Block016.half0285 GramData.Block016.half0285Geometry half0285 = true :=
  (Bool.and_eq_true_iff.mp half0285_checked).1
theorem half0285_plan_check : HalfRowSemantics.check GramData.Block016.half0285.rows
    GramData.Block016.half0285Geometry HalfCapacityData.lines half0285Plan = true :=
  (Bool.and_eq_true_iff.mp half0285_checked).2

private theorem half0286_checked : Entry.check
    ⟨GramData.Block016.half0286, GramData.Block016.half0286Geometry, half0286, half0286Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0286_check : check GramData.Block016.half0286 GramData.Block016.half0286Geometry half0286 = true :=
  (Bool.and_eq_true_iff.mp half0286_checked).1
theorem half0286_plan_check : HalfRowSemantics.check GramData.Block016.half0286.rows
    GramData.Block016.half0286Geometry HalfCapacityData.lines half0286Plan = true :=
  (Bool.and_eq_true_iff.mp half0286_checked).2

private theorem half0287_checked : Entry.check
    ⟨GramData.Block016.half0287, GramData.Block016.half0287Geometry, half0287, half0287Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0287_check : check GramData.Block016.half0287 GramData.Block016.half0287Geometry half0287 = true :=
  (Bool.and_eq_true_iff.mp half0287_checked).1
theorem half0287_plan_check : HalfRowSemantics.check GramData.Block016.half0287.rows
    GramData.Block016.half0287Geometry HalfCapacityData.lines half0287Plan = true :=
  (Bool.and_eq_true_iff.mp half0287_checked).2

private theorem half0288_checked : Entry.check
    ⟨GramData.Block016.half0288, GramData.Block016.half0288Geometry, half0288, half0288Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0288_check : check GramData.Block016.half0288 GramData.Block016.half0288Geometry half0288 = true :=
  (Bool.and_eq_true_iff.mp half0288_checked).1
theorem half0288_plan_check : HalfRowSemantics.check GramData.Block016.half0288.rows
    GramData.Block016.half0288Geometry HalfCapacityData.lines half0288Plan = true :=
  (Bool.and_eq_true_iff.mp half0288_checked).2

private theorem half0289_checked : Entry.check
    ⟨GramData.Block016.half0289, GramData.Block016.half0289Geometry, half0289, half0289Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0289_check : check GramData.Block016.half0289 GramData.Block016.half0289Geometry half0289 = true :=
  (Bool.and_eq_true_iff.mp half0289_checked).1
theorem half0289_plan_check : HalfRowSemantics.check GramData.Block016.half0289.rows
    GramData.Block016.half0289Geometry HalfCapacityData.lines half0289Plan = true :=
  (Bool.and_eq_true_iff.mp half0289_checked).2

private theorem half0290_checked : Entry.check
    ⟨GramData.Block016.half0290, GramData.Block016.half0290Geometry, half0290, half0290Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0290_check : check GramData.Block016.half0290 GramData.Block016.half0290Geometry half0290 = true :=
  (Bool.and_eq_true_iff.mp half0290_checked).1
theorem half0290_plan_check : HalfRowSemantics.check GramData.Block016.half0290.rows
    GramData.Block016.half0290Geometry HalfCapacityData.lines half0290Plan = true :=
  (Bool.and_eq_true_iff.mp half0290_checked).2

private theorem half0291_checked : Entry.check
    ⟨GramData.Block016.half0291, GramData.Block016.half0291Geometry, half0291, half0291Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0291_check : check GramData.Block016.half0291 GramData.Block016.half0291Geometry half0291 = true :=
  (Bool.and_eq_true_iff.mp half0291_checked).1
theorem half0291_plan_check : HalfRowSemantics.check GramData.Block016.half0291.rows
    GramData.Block016.half0291Geometry HalfCapacityData.lines half0291Plan = true :=
  (Bool.and_eq_true_iff.mp half0291_checked).2

private theorem half0292_checked : Entry.check
    ⟨GramData.Block016.half0292, GramData.Block016.half0292Geometry, half0292, half0292Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0292_check : check GramData.Block016.half0292 GramData.Block016.half0292Geometry half0292 = true :=
  (Bool.and_eq_true_iff.mp half0292_checked).1
theorem half0292_plan_check : HalfRowSemantics.check GramData.Block016.half0292.rows
    GramData.Block016.half0292Geometry HalfCapacityData.lines half0292Plan = true :=
  (Bool.and_eq_true_iff.mp half0292_checked).2

private theorem half0293_checked : Entry.check
    ⟨GramData.Block016.half0293, GramData.Block016.half0293Geometry, half0293, half0293Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0293_check : check GramData.Block016.half0293 GramData.Block016.half0293Geometry half0293 = true :=
  (Bool.and_eq_true_iff.mp half0293_checked).1
theorem half0293_plan_check : HalfRowSemantics.check GramData.Block016.half0293.rows
    GramData.Block016.half0293Geometry HalfCapacityData.lines half0293Plan = true :=
  (Bool.and_eq_true_iff.mp half0293_checked).2

private theorem half0294_checked : Entry.check
    ⟨GramData.Block016.half0294, GramData.Block016.half0294Geometry, half0294, half0294Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0294_check : check GramData.Block016.half0294 GramData.Block016.half0294Geometry half0294 = true :=
  (Bool.and_eq_true_iff.mp half0294_checked).1
theorem half0294_plan_check : HalfRowSemantics.check GramData.Block016.half0294.rows
    GramData.Block016.half0294Geometry HalfCapacityData.lines half0294Plan = true :=
  (Bool.and_eq_true_iff.mp half0294_checked).2

private theorem half0295_checked : Entry.check
    ⟨GramData.Block016.half0295, GramData.Block016.half0295Geometry, half0295, half0295Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0295_check : check GramData.Block016.half0295 GramData.Block016.half0295Geometry half0295 = true :=
  (Bool.and_eq_true_iff.mp half0295_checked).1
theorem half0295_plan_check : HalfRowSemantics.check GramData.Block016.half0295.rows
    GramData.Block016.half0295Geometry HalfCapacityData.lines half0295Plan = true :=
  (Bool.and_eq_true_iff.mp half0295_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block016
