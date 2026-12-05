module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block034
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block034
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block034
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gjdgxt 2 -1 2 -g8ttoz 1 -33k8cj 1 @8,1 ajn8v @4,1 33k8ck 4d4c9y 2jqkx5 -3lvkei 1 g51a6x 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 33k8ci @q,5 @m,2 -1 \
@m,2 3tkva0 -ip8p4 1 gj2w74 @18,i @m,1 @1u,l @m,9 -fvqfcm 1 4m3qwy @1y,5 @4,1 d3ece @4,1 1ijikh 32up83 2peaoa 11dth3 1 gi76co @2g,7 @14,2 @q,2 -4m3qwz \
@m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r -fdkc4m 1 6366q0 @1y,5 @4,1 i6381 @4,1 1h2ft3 37ruyy 2pbz2e 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 -6366q1 @m,3 @4,1 @m,3 \
-7ytnij 1 ehqak8 @m,r @1u,4 @3o,5 v9hke @4,1 2zlydj 4gaoqs 2om69q @1u,8 @32,4 @18,4 @m,2 @4,1 @m,3 @3o,c @m,i @1u,c 4g6w4d 3yaklu @1u,k @m,2 @18,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0568 : Certificate := decoded.getD 0 defaultCertificate
def half0568Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0569 : Certificate := decoded.getD 1 defaultCertificate
def half0569Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0570 : Certificate := decoded.getD 2 defaultCertificate
def half0570Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0571 : Certificate := decoded.getD 3 defaultCertificate
def half0571Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0572 : Certificate := decoded.getD 4 defaultCertificate
def half0572Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0573 : Certificate := decoded.getD 5 defaultCertificate
def half0573Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0574 : Certificate := decoded.getD 6 defaultCertificate
def half0574Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0575 : Certificate := decoded.getD 7 defaultCertificate
def half0575Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0576 : Certificate := decoded.getD 8 defaultCertificate
def half0576Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0577 : Certificate := decoded.getD 9 defaultCertificate
def half0577Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0578 : Certificate := decoded.getD 10 defaultCertificate
def half0578Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0579 : Certificate := decoded.getD 11 defaultCertificate
def half0579Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0580 : Certificate := decoded.getD 12 defaultCertificate
def half0580Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0581 : Certificate := decoded.getD 13 defaultCertificate
def half0581Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0582 : Certificate := decoded.getD 14 defaultCertificate
def half0582Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0583 : Certificate := decoded.getD 15 defaultCertificate
def half0583Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block034.half0568, GramData.Block034.half0568Geometry, half0568, half0568Plan⟩,
  ⟨GramData.Block034.half0569, GramData.Block034.half0569Geometry, half0569, half0569Plan⟩,
  ⟨GramData.Block034.half0570, GramData.Block034.half0570Geometry, half0570, half0570Plan⟩,
  ⟨GramData.Block034.half0571, GramData.Block034.half0571Geometry, half0571, half0571Plan⟩,
  ⟨GramData.Block034.half0572, GramData.Block034.half0572Geometry, half0572, half0572Plan⟩,
  ⟨GramData.Block034.half0573, GramData.Block034.half0573Geometry, half0573, half0573Plan⟩,
  ⟨GramData.Block034.half0574, GramData.Block034.half0574Geometry, half0574, half0574Plan⟩,
  ⟨GramData.Block034.half0575, GramData.Block034.half0575Geometry, half0575, half0575Plan⟩,
  ⟨GramData.Block034.half0576, GramData.Block034.half0576Geometry, half0576, half0576Plan⟩,
  ⟨GramData.Block034.half0577, GramData.Block034.half0577Geometry, half0577, half0577Plan⟩,
  ⟨GramData.Block034.half0578, GramData.Block034.half0578Geometry, half0578, half0578Plan⟩,
  ⟨GramData.Block034.half0579, GramData.Block034.half0579Geometry, half0579, half0579Plan⟩,
  ⟨GramData.Block034.half0580, GramData.Block034.half0580Geometry, half0580, half0580Plan⟩,
  ⟨GramData.Block034.half0581, GramData.Block034.half0581Geometry, half0581, half0581Plan⟩,
  ⟨GramData.Block034.half0582, GramData.Block034.half0582Geometry, half0582, half0582Plan⟩,
  ⟨GramData.Block034.half0583, GramData.Block034.half0583Geometry, half0583, half0583Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0568_checked : Entry.check
    ⟨GramData.Block034.half0568, GramData.Block034.half0568Geometry, half0568, half0568Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0568_check : check GramData.Block034.half0568 GramData.Block034.half0568Geometry half0568 = true :=
  (Bool.and_eq_true_iff.mp half0568_checked).1
theorem half0568_plan_check : HalfRowSemantics.check GramData.Block034.half0568.rows
    GramData.Block034.half0568Geometry HalfCapacityData.lines half0568Plan = true :=
  (Bool.and_eq_true_iff.mp half0568_checked).2

private theorem half0569_checked : Entry.check
    ⟨GramData.Block034.half0569, GramData.Block034.half0569Geometry, half0569, half0569Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0569_check : check GramData.Block034.half0569 GramData.Block034.half0569Geometry half0569 = true :=
  (Bool.and_eq_true_iff.mp half0569_checked).1
theorem half0569_plan_check : HalfRowSemantics.check GramData.Block034.half0569.rows
    GramData.Block034.half0569Geometry HalfCapacityData.lines half0569Plan = true :=
  (Bool.and_eq_true_iff.mp half0569_checked).2

private theorem half0570_checked : Entry.check
    ⟨GramData.Block034.half0570, GramData.Block034.half0570Geometry, half0570, half0570Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0570_check : check GramData.Block034.half0570 GramData.Block034.half0570Geometry half0570 = true :=
  (Bool.and_eq_true_iff.mp half0570_checked).1
theorem half0570_plan_check : HalfRowSemantics.check GramData.Block034.half0570.rows
    GramData.Block034.half0570Geometry HalfCapacityData.lines half0570Plan = true :=
  (Bool.and_eq_true_iff.mp half0570_checked).2

private theorem half0571_checked : Entry.check
    ⟨GramData.Block034.half0571, GramData.Block034.half0571Geometry, half0571, half0571Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0571_check : check GramData.Block034.half0571 GramData.Block034.half0571Geometry half0571 = true :=
  (Bool.and_eq_true_iff.mp half0571_checked).1
theorem half0571_plan_check : HalfRowSemantics.check GramData.Block034.half0571.rows
    GramData.Block034.half0571Geometry HalfCapacityData.lines half0571Plan = true :=
  (Bool.and_eq_true_iff.mp half0571_checked).2

private theorem half0572_checked : Entry.check
    ⟨GramData.Block034.half0572, GramData.Block034.half0572Geometry, half0572, half0572Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0572_check : check GramData.Block034.half0572 GramData.Block034.half0572Geometry half0572 = true :=
  (Bool.and_eq_true_iff.mp half0572_checked).1
theorem half0572_plan_check : HalfRowSemantics.check GramData.Block034.half0572.rows
    GramData.Block034.half0572Geometry HalfCapacityData.lines half0572Plan = true :=
  (Bool.and_eq_true_iff.mp half0572_checked).2

private theorem half0573_checked : Entry.check
    ⟨GramData.Block034.half0573, GramData.Block034.half0573Geometry, half0573, half0573Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0573_check : check GramData.Block034.half0573 GramData.Block034.half0573Geometry half0573 = true :=
  (Bool.and_eq_true_iff.mp half0573_checked).1
theorem half0573_plan_check : HalfRowSemantics.check GramData.Block034.half0573.rows
    GramData.Block034.half0573Geometry HalfCapacityData.lines half0573Plan = true :=
  (Bool.and_eq_true_iff.mp half0573_checked).2

private theorem half0574_checked : Entry.check
    ⟨GramData.Block034.half0574, GramData.Block034.half0574Geometry, half0574, half0574Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0574_check : check GramData.Block034.half0574 GramData.Block034.half0574Geometry half0574 = true :=
  (Bool.and_eq_true_iff.mp half0574_checked).1
theorem half0574_plan_check : HalfRowSemantics.check GramData.Block034.half0574.rows
    GramData.Block034.half0574Geometry HalfCapacityData.lines half0574Plan = true :=
  (Bool.and_eq_true_iff.mp half0574_checked).2

private theorem half0575_checked : Entry.check
    ⟨GramData.Block034.half0575, GramData.Block034.half0575Geometry, half0575, half0575Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0575_check : check GramData.Block034.half0575 GramData.Block034.half0575Geometry half0575 = true :=
  (Bool.and_eq_true_iff.mp half0575_checked).1
theorem half0575_plan_check : HalfRowSemantics.check GramData.Block034.half0575.rows
    GramData.Block034.half0575Geometry HalfCapacityData.lines half0575Plan = true :=
  (Bool.and_eq_true_iff.mp half0575_checked).2

private theorem half0576_checked : Entry.check
    ⟨GramData.Block034.half0576, GramData.Block034.half0576Geometry, half0576, half0576Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0576_check : check GramData.Block034.half0576 GramData.Block034.half0576Geometry half0576 = true :=
  (Bool.and_eq_true_iff.mp half0576_checked).1
theorem half0576_plan_check : HalfRowSemantics.check GramData.Block034.half0576.rows
    GramData.Block034.half0576Geometry HalfCapacityData.lines half0576Plan = true :=
  (Bool.and_eq_true_iff.mp half0576_checked).2

private theorem half0577_checked : Entry.check
    ⟨GramData.Block034.half0577, GramData.Block034.half0577Geometry, half0577, half0577Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0577_check : check GramData.Block034.half0577 GramData.Block034.half0577Geometry half0577 = true :=
  (Bool.and_eq_true_iff.mp half0577_checked).1
theorem half0577_plan_check : HalfRowSemantics.check GramData.Block034.half0577.rows
    GramData.Block034.half0577Geometry HalfCapacityData.lines half0577Plan = true :=
  (Bool.and_eq_true_iff.mp half0577_checked).2

private theorem half0578_checked : Entry.check
    ⟨GramData.Block034.half0578, GramData.Block034.half0578Geometry, half0578, half0578Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0578_check : check GramData.Block034.half0578 GramData.Block034.half0578Geometry half0578 = true :=
  (Bool.and_eq_true_iff.mp half0578_checked).1
theorem half0578_plan_check : HalfRowSemantics.check GramData.Block034.half0578.rows
    GramData.Block034.half0578Geometry HalfCapacityData.lines half0578Plan = true :=
  (Bool.and_eq_true_iff.mp half0578_checked).2

private theorem half0579_checked : Entry.check
    ⟨GramData.Block034.half0579, GramData.Block034.half0579Geometry, half0579, half0579Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0579_check : check GramData.Block034.half0579 GramData.Block034.half0579Geometry half0579 = true :=
  (Bool.and_eq_true_iff.mp half0579_checked).1
theorem half0579_plan_check : HalfRowSemantics.check GramData.Block034.half0579.rows
    GramData.Block034.half0579Geometry HalfCapacityData.lines half0579Plan = true :=
  (Bool.and_eq_true_iff.mp half0579_checked).2

private theorem half0580_checked : Entry.check
    ⟨GramData.Block034.half0580, GramData.Block034.half0580Geometry, half0580, half0580Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0580_check : check GramData.Block034.half0580 GramData.Block034.half0580Geometry half0580 = true :=
  (Bool.and_eq_true_iff.mp half0580_checked).1
theorem half0580_plan_check : HalfRowSemantics.check GramData.Block034.half0580.rows
    GramData.Block034.half0580Geometry HalfCapacityData.lines half0580Plan = true :=
  (Bool.and_eq_true_iff.mp half0580_checked).2

private theorem half0581_checked : Entry.check
    ⟨GramData.Block034.half0581, GramData.Block034.half0581Geometry, half0581, half0581Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0581_check : check GramData.Block034.half0581 GramData.Block034.half0581Geometry half0581 = true :=
  (Bool.and_eq_true_iff.mp half0581_checked).1
theorem half0581_plan_check : HalfRowSemantics.check GramData.Block034.half0581.rows
    GramData.Block034.half0581Geometry HalfCapacityData.lines half0581Plan = true :=
  (Bool.and_eq_true_iff.mp half0581_checked).2

private theorem half0582_checked : Entry.check
    ⟨GramData.Block034.half0582, GramData.Block034.half0582Geometry, half0582, half0582Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0582_check : check GramData.Block034.half0582 GramData.Block034.half0582Geometry half0582 = true :=
  (Bool.and_eq_true_iff.mp half0582_checked).1
theorem half0582_plan_check : HalfRowSemantics.check GramData.Block034.half0582.rows
    GramData.Block034.half0582Geometry HalfCapacityData.lines half0582Plan = true :=
  (Bool.and_eq_true_iff.mp half0582_checked).2

private theorem half0583_checked : Entry.check
    ⟨GramData.Block034.half0583, GramData.Block034.half0583Geometry, half0583, half0583Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0583_check : check GramData.Block034.half0583 GramData.Block034.half0583Geometry half0583 = true :=
  (Bool.and_eq_true_iff.mp half0583_checked).1
theorem half0583_plan_check : HalfRowSemantics.check GramData.Block034.half0583.rows
    GramData.Block034.half0583Geometry HalfCapacityData.lines half0583Plan = true :=
  (Bool.and_eq_true_iff.mp half0583_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block034
