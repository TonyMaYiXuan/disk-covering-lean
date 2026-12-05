module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block033
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block033
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block033
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 6366q0 1 -fvqfcm 1 4m3qwy @4,2 i6381 @4,1 1h2ft3 37ruyy 2pbz2e 2l4xlt 1 gc1l78 1 -eypl0t 1 71hxej @i,3 -4m3qwz 1 @q,2 -6366q1 @m,3 \
@4,1 @m,3 -7ytnij 1 ehqak8 @m,r @1u,4 -g8ttoz 1 33k8ci @4,2 v9hke @4,1 2zlydj 4g6w4d 2o8t04 @1u,8 @i,2 -33k8cj @18,5 @m,2 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r \
@1u,c 4gaoqs 3y6rzf @1u,k @m,2 @1u,k @m,a -ggqcj1 1 1k12ft 1 -gjdgxt 2 -1 2 @4,1 2n4et -1 1k12fv 2yt1uz 2nvgo7 -22mbqq 1 geoglp @m,5 @i,4 @q,2 -1k12fu \
@8,2 2n4et @4,1 @m,3 -3lvkei 1 g51a6x @m,r @3k,4 @1y,4 @4,1 7wiu3 @4,1 1jj5wq 2zttea 2oxz2g -ip8p4 1 gj2w74 @2g,7 @14,2 @36,4 @m,2 @4,1 @m,3 -53zb1f 1 \
fq8fwk @m,r @1u,4 @3o,5 ajn8v -1 33k8ck 4d4c9y 2jqkx5 @1u,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0552 : Certificate := decoded.getD 0 defaultCertificate
def half0552Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0553 : Certificate := decoded.getD 1 defaultCertificate
def half0553Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0554 : Certificate := decoded.getD 2 defaultCertificate
def half0554Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0555 : Certificate := decoded.getD 3 defaultCertificate
def half0555Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0556 : Certificate := decoded.getD 4 defaultCertificate
def half0556Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0557 : Certificate := decoded.getD 5 defaultCertificate
def half0557Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0558 : Certificate := decoded.getD 6 defaultCertificate
def half0558Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0559 : Certificate := decoded.getD 7 defaultCertificate
def half0559Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0560 : Certificate := decoded.getD 8 defaultCertificate
def half0560Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0561 : Certificate := decoded.getD 9 defaultCertificate
def half0561Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0562 : Certificate := decoded.getD 10 defaultCertificate
def half0562Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0563 : Certificate := decoded.getD 11 defaultCertificate
def half0563Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0564 : Certificate := decoded.getD 12 defaultCertificate
def half0564Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0565 : Certificate := decoded.getD 13 defaultCertificate
def half0565Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0566 : Certificate := decoded.getD 14 defaultCertificate
def half0566Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0567 : Certificate := decoded.getD 15 defaultCertificate
def half0567Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block033.half0552, GramData.Block033.half0552Geometry, half0552, half0552Plan⟩,
  ⟨GramData.Block033.half0553, GramData.Block033.half0553Geometry, half0553, half0553Plan⟩,
  ⟨GramData.Block033.half0554, GramData.Block033.half0554Geometry, half0554, half0554Plan⟩,
  ⟨GramData.Block033.half0555, GramData.Block033.half0555Geometry, half0555, half0555Plan⟩,
  ⟨GramData.Block033.half0556, GramData.Block033.half0556Geometry, half0556, half0556Plan⟩,
  ⟨GramData.Block033.half0557, GramData.Block033.half0557Geometry, half0557, half0557Plan⟩,
  ⟨GramData.Block033.half0558, GramData.Block033.half0558Geometry, half0558, half0558Plan⟩,
  ⟨GramData.Block033.half0559, GramData.Block033.half0559Geometry, half0559, half0559Plan⟩,
  ⟨GramData.Block033.half0560, GramData.Block033.half0560Geometry, half0560, half0560Plan⟩,
  ⟨GramData.Block033.half0561, GramData.Block033.half0561Geometry, half0561, half0561Plan⟩,
  ⟨GramData.Block033.half0562, GramData.Block033.half0562Geometry, half0562, half0562Plan⟩,
  ⟨GramData.Block033.half0563, GramData.Block033.half0563Geometry, half0563, half0563Plan⟩,
  ⟨GramData.Block033.half0564, GramData.Block033.half0564Geometry, half0564, half0564Plan⟩,
  ⟨GramData.Block033.half0565, GramData.Block033.half0565Geometry, half0565, half0565Plan⟩,
  ⟨GramData.Block033.half0566, GramData.Block033.half0566Geometry, half0566, half0566Plan⟩,
  ⟨GramData.Block033.half0567, GramData.Block033.half0567Geometry, half0567, half0567Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0552_checked : Entry.check
    ⟨GramData.Block033.half0552, GramData.Block033.half0552Geometry, half0552, half0552Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0552_check : check GramData.Block033.half0552 GramData.Block033.half0552Geometry half0552 = true :=
  (Bool.and_eq_true_iff.mp half0552_checked).1
theorem half0552_plan_check : HalfRowSemantics.check GramData.Block033.half0552.rows
    GramData.Block033.half0552Geometry HalfCapacityData.lines half0552Plan = true :=
  (Bool.and_eq_true_iff.mp half0552_checked).2

private theorem half0553_checked : Entry.check
    ⟨GramData.Block033.half0553, GramData.Block033.half0553Geometry, half0553, half0553Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0553_check : check GramData.Block033.half0553 GramData.Block033.half0553Geometry half0553 = true :=
  (Bool.and_eq_true_iff.mp half0553_checked).1
theorem half0553_plan_check : HalfRowSemantics.check GramData.Block033.half0553.rows
    GramData.Block033.half0553Geometry HalfCapacityData.lines half0553Plan = true :=
  (Bool.and_eq_true_iff.mp half0553_checked).2

private theorem half0554_checked : Entry.check
    ⟨GramData.Block033.half0554, GramData.Block033.half0554Geometry, half0554, half0554Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0554_check : check GramData.Block033.half0554 GramData.Block033.half0554Geometry half0554 = true :=
  (Bool.and_eq_true_iff.mp half0554_checked).1
theorem half0554_plan_check : HalfRowSemantics.check GramData.Block033.half0554.rows
    GramData.Block033.half0554Geometry HalfCapacityData.lines half0554Plan = true :=
  (Bool.and_eq_true_iff.mp half0554_checked).2

private theorem half0555_checked : Entry.check
    ⟨GramData.Block033.half0555, GramData.Block033.half0555Geometry, half0555, half0555Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0555_check : check GramData.Block033.half0555 GramData.Block033.half0555Geometry half0555 = true :=
  (Bool.and_eq_true_iff.mp half0555_checked).1
theorem half0555_plan_check : HalfRowSemantics.check GramData.Block033.half0555.rows
    GramData.Block033.half0555Geometry HalfCapacityData.lines half0555Plan = true :=
  (Bool.and_eq_true_iff.mp half0555_checked).2

private theorem half0556_checked : Entry.check
    ⟨GramData.Block033.half0556, GramData.Block033.half0556Geometry, half0556, half0556Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0556_check : check GramData.Block033.half0556 GramData.Block033.half0556Geometry half0556 = true :=
  (Bool.and_eq_true_iff.mp half0556_checked).1
theorem half0556_plan_check : HalfRowSemantics.check GramData.Block033.half0556.rows
    GramData.Block033.half0556Geometry HalfCapacityData.lines half0556Plan = true :=
  (Bool.and_eq_true_iff.mp half0556_checked).2

private theorem half0557_checked : Entry.check
    ⟨GramData.Block033.half0557, GramData.Block033.half0557Geometry, half0557, half0557Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0557_check : check GramData.Block033.half0557 GramData.Block033.half0557Geometry half0557 = true :=
  (Bool.and_eq_true_iff.mp half0557_checked).1
theorem half0557_plan_check : HalfRowSemantics.check GramData.Block033.half0557.rows
    GramData.Block033.half0557Geometry HalfCapacityData.lines half0557Plan = true :=
  (Bool.and_eq_true_iff.mp half0557_checked).2

private theorem half0558_checked : Entry.check
    ⟨GramData.Block033.half0558, GramData.Block033.half0558Geometry, half0558, half0558Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0558_check : check GramData.Block033.half0558 GramData.Block033.half0558Geometry half0558 = true :=
  (Bool.and_eq_true_iff.mp half0558_checked).1
theorem half0558_plan_check : HalfRowSemantics.check GramData.Block033.half0558.rows
    GramData.Block033.half0558Geometry HalfCapacityData.lines half0558Plan = true :=
  (Bool.and_eq_true_iff.mp half0558_checked).2

private theorem half0559_checked : Entry.check
    ⟨GramData.Block033.half0559, GramData.Block033.half0559Geometry, half0559, half0559Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0559_check : check GramData.Block033.half0559 GramData.Block033.half0559Geometry half0559 = true :=
  (Bool.and_eq_true_iff.mp half0559_checked).1
theorem half0559_plan_check : HalfRowSemantics.check GramData.Block033.half0559.rows
    GramData.Block033.half0559Geometry HalfCapacityData.lines half0559Plan = true :=
  (Bool.and_eq_true_iff.mp half0559_checked).2

private theorem half0560_checked : Entry.check
    ⟨GramData.Block033.half0560, GramData.Block033.half0560Geometry, half0560, half0560Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0560_check : check GramData.Block033.half0560 GramData.Block033.half0560Geometry half0560 = true :=
  (Bool.and_eq_true_iff.mp half0560_checked).1
theorem half0560_plan_check : HalfRowSemantics.check GramData.Block033.half0560.rows
    GramData.Block033.half0560Geometry HalfCapacityData.lines half0560Plan = true :=
  (Bool.and_eq_true_iff.mp half0560_checked).2

private theorem half0561_checked : Entry.check
    ⟨GramData.Block033.half0561, GramData.Block033.half0561Geometry, half0561, half0561Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0561_check : check GramData.Block033.half0561 GramData.Block033.half0561Geometry half0561 = true :=
  (Bool.and_eq_true_iff.mp half0561_checked).1
theorem half0561_plan_check : HalfRowSemantics.check GramData.Block033.half0561.rows
    GramData.Block033.half0561Geometry HalfCapacityData.lines half0561Plan = true :=
  (Bool.and_eq_true_iff.mp half0561_checked).2

private theorem half0562_checked : Entry.check
    ⟨GramData.Block033.half0562, GramData.Block033.half0562Geometry, half0562, half0562Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0562_check : check GramData.Block033.half0562 GramData.Block033.half0562Geometry half0562 = true :=
  (Bool.and_eq_true_iff.mp half0562_checked).1
theorem half0562_plan_check : HalfRowSemantics.check GramData.Block033.half0562.rows
    GramData.Block033.half0562Geometry HalfCapacityData.lines half0562Plan = true :=
  (Bool.and_eq_true_iff.mp half0562_checked).2

private theorem half0563_checked : Entry.check
    ⟨GramData.Block033.half0563, GramData.Block033.half0563Geometry, half0563, half0563Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0563_check : check GramData.Block033.half0563 GramData.Block033.half0563Geometry half0563 = true :=
  (Bool.and_eq_true_iff.mp half0563_checked).1
theorem half0563_plan_check : HalfRowSemantics.check GramData.Block033.half0563.rows
    GramData.Block033.half0563Geometry HalfCapacityData.lines half0563Plan = true :=
  (Bool.and_eq_true_iff.mp half0563_checked).2

private theorem half0564_checked : Entry.check
    ⟨GramData.Block033.half0564, GramData.Block033.half0564Geometry, half0564, half0564Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0564_check : check GramData.Block033.half0564 GramData.Block033.half0564Geometry half0564 = true :=
  (Bool.and_eq_true_iff.mp half0564_checked).1
theorem half0564_plan_check : HalfRowSemantics.check GramData.Block033.half0564.rows
    GramData.Block033.half0564Geometry HalfCapacityData.lines half0564Plan = true :=
  (Bool.and_eq_true_iff.mp half0564_checked).2

private theorem half0565_checked : Entry.check
    ⟨GramData.Block033.half0565, GramData.Block033.half0565Geometry, half0565, half0565Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0565_check : check GramData.Block033.half0565 GramData.Block033.half0565Geometry half0565 = true :=
  (Bool.and_eq_true_iff.mp half0565_checked).1
theorem half0565_plan_check : HalfRowSemantics.check GramData.Block033.half0565.rows
    GramData.Block033.half0565Geometry HalfCapacityData.lines half0565Plan = true :=
  (Bool.and_eq_true_iff.mp half0565_checked).2

private theorem half0566_checked : Entry.check
    ⟨GramData.Block033.half0566, GramData.Block033.half0566Geometry, half0566, half0566Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0566_check : check GramData.Block033.half0566 GramData.Block033.half0566Geometry half0566 = true :=
  (Bool.and_eq_true_iff.mp half0566_checked).1
theorem half0566_plan_check : HalfRowSemantics.check GramData.Block033.half0566.rows
    GramData.Block033.half0566Geometry HalfCapacityData.lines half0566Plan = true :=
  (Bool.and_eq_true_iff.mp half0566_checked).2

private theorem half0567_checked : Entry.check
    ⟨GramData.Block033.half0567, GramData.Block033.half0567Geometry, half0567, half0567Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0567_check : check GramData.Block033.half0567 GramData.Block033.half0567Geometry half0567 = true :=
  (Bool.and_eq_true_iff.mp half0567_checked).1
theorem half0567_plan_check : HalfRowSemantics.check GramData.Block033.half0567.rows
    GramData.Block033.half0567Geometry HalfCapacityData.lines half0567Plan = true :=
  (Bool.and_eq_true_iff.mp half0567_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block033
