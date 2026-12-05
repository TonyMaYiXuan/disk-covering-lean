module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block032
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block032
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block032
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fvqfcm 1 -4m3qwz 1 -fdkc4m 1 -6366q1 1 @8,1 i6381 @4,1 1h2ft3 37wjsq 2pf2c5 -7ytnij 1 ehqak8 1 -eypl0t 1 71hxej 1 -ggqcj1 1 1k12ft 1 -gjdgxt \
2 -1 2 @4,1 2n4et -1 1k12fv 2yt1uz 2nvgo7 -22mbqq 1 geoglp @m,5 @i,4 @q,2 -1k12fu @8,2 2n4et @4,1 @m,3 -3lvkei 1 g51a6x @m,r -g8ttoz 1 33k8ci @1y,5 @4,1 \
7wiu3 @4,1 1jj5wq 2zttea 2oxz2g -ip8p4 1 gj2w74 @2g,7 @14,2 @q,2 -33k8cj @m,3 @4,1 @m,3 -53zb1f 1 fq8fwk @m,r @1u,4 @3o,5 ajn8v -1 33k8ck 4d4c9y 2jmcb9 \
@1u,8 @i,4 @18,4 @m,2 @4,1 @m,3 @3o,c @m,i @1u,d 3tkva0 @1u,l @m,1 @1u,l @m,9 @7y,2 4m3qwy @1y,5 @4,1 d3ece @4,1 1ijikh 32up83 2peaoa 11dth3 1 gi76co \
@2g,7 @14,2 @8o,4 @m,2 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0536 : Certificate := decoded.getD 0 defaultCertificate
def half0536Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0537 : Certificate := decoded.getD 1 defaultCertificate
def half0537Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0538 : Certificate := decoded.getD 2 defaultCertificate
def half0538Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0539 : Certificate := decoded.getD 3 defaultCertificate
def half0539Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0540 : Certificate := decoded.getD 4 defaultCertificate
def half0540Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0541 : Certificate := decoded.getD 5 defaultCertificate
def half0541Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0542 : Certificate := decoded.getD 6 defaultCertificate
def half0542Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0543 : Certificate := decoded.getD 7 defaultCertificate
def half0543Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0544 : Certificate := decoded.getD 8 defaultCertificate
def half0544Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0545 : Certificate := decoded.getD 9 defaultCertificate
def half0545Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0546 : Certificate := decoded.getD 10 defaultCertificate
def half0546Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0547 : Certificate := decoded.getD 11 defaultCertificate
def half0547Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0548 : Certificate := decoded.getD 12 defaultCertificate
def half0548Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0549 : Certificate := decoded.getD 13 defaultCertificate
def half0549Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0550 : Certificate := decoded.getD 14 defaultCertificate
def half0550Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0551 : Certificate := decoded.getD 15 defaultCertificate
def half0551Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block032.half0536, GramData.Block032.half0536Geometry, half0536, half0536Plan⟩,
  ⟨GramData.Block032.half0537, GramData.Block032.half0537Geometry, half0537, half0537Plan⟩,
  ⟨GramData.Block032.half0538, GramData.Block032.half0538Geometry, half0538, half0538Plan⟩,
  ⟨GramData.Block032.half0539, GramData.Block032.half0539Geometry, half0539, half0539Plan⟩,
  ⟨GramData.Block032.half0540, GramData.Block032.half0540Geometry, half0540, half0540Plan⟩,
  ⟨GramData.Block032.half0541, GramData.Block032.half0541Geometry, half0541, half0541Plan⟩,
  ⟨GramData.Block032.half0542, GramData.Block032.half0542Geometry, half0542, half0542Plan⟩,
  ⟨GramData.Block032.half0543, GramData.Block032.half0543Geometry, half0543, half0543Plan⟩,
  ⟨GramData.Block032.half0544, GramData.Block032.half0544Geometry, half0544, half0544Plan⟩,
  ⟨GramData.Block032.half0545, GramData.Block032.half0545Geometry, half0545, half0545Plan⟩,
  ⟨GramData.Block032.half0546, GramData.Block032.half0546Geometry, half0546, half0546Plan⟩,
  ⟨GramData.Block032.half0547, GramData.Block032.half0547Geometry, half0547, half0547Plan⟩,
  ⟨GramData.Block032.half0548, GramData.Block032.half0548Geometry, half0548, half0548Plan⟩,
  ⟨GramData.Block032.half0549, GramData.Block032.half0549Geometry, half0549, half0549Plan⟩,
  ⟨GramData.Block032.half0550, GramData.Block032.half0550Geometry, half0550, half0550Plan⟩,
  ⟨GramData.Block032.half0551, GramData.Block032.half0551Geometry, half0551, half0551Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0536_checked : Entry.check
    ⟨GramData.Block032.half0536, GramData.Block032.half0536Geometry, half0536, half0536Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0536_check : check GramData.Block032.half0536 GramData.Block032.half0536Geometry half0536 = true :=
  (Bool.and_eq_true_iff.mp half0536_checked).1
theorem half0536_plan_check : HalfRowSemantics.check GramData.Block032.half0536.rows
    GramData.Block032.half0536Geometry HalfCapacityData.lines half0536Plan = true :=
  (Bool.and_eq_true_iff.mp half0536_checked).2

private theorem half0537_checked : Entry.check
    ⟨GramData.Block032.half0537, GramData.Block032.half0537Geometry, half0537, half0537Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0537_check : check GramData.Block032.half0537 GramData.Block032.half0537Geometry half0537 = true :=
  (Bool.and_eq_true_iff.mp half0537_checked).1
theorem half0537_plan_check : HalfRowSemantics.check GramData.Block032.half0537.rows
    GramData.Block032.half0537Geometry HalfCapacityData.lines half0537Plan = true :=
  (Bool.and_eq_true_iff.mp half0537_checked).2

private theorem half0538_checked : Entry.check
    ⟨GramData.Block032.half0538, GramData.Block032.half0538Geometry, half0538, half0538Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0538_check : check GramData.Block032.half0538 GramData.Block032.half0538Geometry half0538 = true :=
  (Bool.and_eq_true_iff.mp half0538_checked).1
theorem half0538_plan_check : HalfRowSemantics.check GramData.Block032.half0538.rows
    GramData.Block032.half0538Geometry HalfCapacityData.lines half0538Plan = true :=
  (Bool.and_eq_true_iff.mp half0538_checked).2

private theorem half0539_checked : Entry.check
    ⟨GramData.Block032.half0539, GramData.Block032.half0539Geometry, half0539, half0539Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0539_check : check GramData.Block032.half0539 GramData.Block032.half0539Geometry half0539 = true :=
  (Bool.and_eq_true_iff.mp half0539_checked).1
theorem half0539_plan_check : HalfRowSemantics.check GramData.Block032.half0539.rows
    GramData.Block032.half0539Geometry HalfCapacityData.lines half0539Plan = true :=
  (Bool.and_eq_true_iff.mp half0539_checked).2

private theorem half0540_checked : Entry.check
    ⟨GramData.Block032.half0540, GramData.Block032.half0540Geometry, half0540, half0540Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0540_check : check GramData.Block032.half0540 GramData.Block032.half0540Geometry half0540 = true :=
  (Bool.and_eq_true_iff.mp half0540_checked).1
theorem half0540_plan_check : HalfRowSemantics.check GramData.Block032.half0540.rows
    GramData.Block032.half0540Geometry HalfCapacityData.lines half0540Plan = true :=
  (Bool.and_eq_true_iff.mp half0540_checked).2

private theorem half0541_checked : Entry.check
    ⟨GramData.Block032.half0541, GramData.Block032.half0541Geometry, half0541, half0541Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0541_check : check GramData.Block032.half0541 GramData.Block032.half0541Geometry half0541 = true :=
  (Bool.and_eq_true_iff.mp half0541_checked).1
theorem half0541_plan_check : HalfRowSemantics.check GramData.Block032.half0541.rows
    GramData.Block032.half0541Geometry HalfCapacityData.lines half0541Plan = true :=
  (Bool.and_eq_true_iff.mp half0541_checked).2

private theorem half0542_checked : Entry.check
    ⟨GramData.Block032.half0542, GramData.Block032.half0542Geometry, half0542, half0542Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0542_check : check GramData.Block032.half0542 GramData.Block032.half0542Geometry half0542 = true :=
  (Bool.and_eq_true_iff.mp half0542_checked).1
theorem half0542_plan_check : HalfRowSemantics.check GramData.Block032.half0542.rows
    GramData.Block032.half0542Geometry HalfCapacityData.lines half0542Plan = true :=
  (Bool.and_eq_true_iff.mp half0542_checked).2

private theorem half0543_checked : Entry.check
    ⟨GramData.Block032.half0543, GramData.Block032.half0543Geometry, half0543, half0543Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0543_check : check GramData.Block032.half0543 GramData.Block032.half0543Geometry half0543 = true :=
  (Bool.and_eq_true_iff.mp half0543_checked).1
theorem half0543_plan_check : HalfRowSemantics.check GramData.Block032.half0543.rows
    GramData.Block032.half0543Geometry HalfCapacityData.lines half0543Plan = true :=
  (Bool.and_eq_true_iff.mp half0543_checked).2

private theorem half0544_checked : Entry.check
    ⟨GramData.Block032.half0544, GramData.Block032.half0544Geometry, half0544, half0544Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0544_check : check GramData.Block032.half0544 GramData.Block032.half0544Geometry half0544 = true :=
  (Bool.and_eq_true_iff.mp half0544_checked).1
theorem half0544_plan_check : HalfRowSemantics.check GramData.Block032.half0544.rows
    GramData.Block032.half0544Geometry HalfCapacityData.lines half0544Plan = true :=
  (Bool.and_eq_true_iff.mp half0544_checked).2

private theorem half0545_checked : Entry.check
    ⟨GramData.Block032.half0545, GramData.Block032.half0545Geometry, half0545, half0545Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0545_check : check GramData.Block032.half0545 GramData.Block032.half0545Geometry half0545 = true :=
  (Bool.and_eq_true_iff.mp half0545_checked).1
theorem half0545_plan_check : HalfRowSemantics.check GramData.Block032.half0545.rows
    GramData.Block032.half0545Geometry HalfCapacityData.lines half0545Plan = true :=
  (Bool.and_eq_true_iff.mp half0545_checked).2

private theorem half0546_checked : Entry.check
    ⟨GramData.Block032.half0546, GramData.Block032.half0546Geometry, half0546, half0546Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0546_check : check GramData.Block032.half0546 GramData.Block032.half0546Geometry half0546 = true :=
  (Bool.and_eq_true_iff.mp half0546_checked).1
theorem half0546_plan_check : HalfRowSemantics.check GramData.Block032.half0546.rows
    GramData.Block032.half0546Geometry HalfCapacityData.lines half0546Plan = true :=
  (Bool.and_eq_true_iff.mp half0546_checked).2

private theorem half0547_checked : Entry.check
    ⟨GramData.Block032.half0547, GramData.Block032.half0547Geometry, half0547, half0547Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0547_check : check GramData.Block032.half0547 GramData.Block032.half0547Geometry half0547 = true :=
  (Bool.and_eq_true_iff.mp half0547_checked).1
theorem half0547_plan_check : HalfRowSemantics.check GramData.Block032.half0547.rows
    GramData.Block032.half0547Geometry HalfCapacityData.lines half0547Plan = true :=
  (Bool.and_eq_true_iff.mp half0547_checked).2

private theorem half0548_checked : Entry.check
    ⟨GramData.Block032.half0548, GramData.Block032.half0548Geometry, half0548, half0548Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0548_check : check GramData.Block032.half0548 GramData.Block032.half0548Geometry half0548 = true :=
  (Bool.and_eq_true_iff.mp half0548_checked).1
theorem half0548_plan_check : HalfRowSemantics.check GramData.Block032.half0548.rows
    GramData.Block032.half0548Geometry HalfCapacityData.lines half0548Plan = true :=
  (Bool.and_eq_true_iff.mp half0548_checked).2

private theorem half0549_checked : Entry.check
    ⟨GramData.Block032.half0549, GramData.Block032.half0549Geometry, half0549, half0549Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0549_check : check GramData.Block032.half0549 GramData.Block032.half0549Geometry half0549 = true :=
  (Bool.and_eq_true_iff.mp half0549_checked).1
theorem half0549_plan_check : HalfRowSemantics.check GramData.Block032.half0549.rows
    GramData.Block032.half0549Geometry HalfCapacityData.lines half0549Plan = true :=
  (Bool.and_eq_true_iff.mp half0549_checked).2

private theorem half0550_checked : Entry.check
    ⟨GramData.Block032.half0550, GramData.Block032.half0550Geometry, half0550, half0550Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0550_check : check GramData.Block032.half0550 GramData.Block032.half0550Geometry half0550 = true :=
  (Bool.and_eq_true_iff.mp half0550_checked).1
theorem half0550_plan_check : HalfRowSemantics.check GramData.Block032.half0550.rows
    GramData.Block032.half0550Geometry HalfCapacityData.lines half0550Plan = true :=
  (Bool.and_eq_true_iff.mp half0550_checked).2

private theorem half0551_checked : Entry.check
    ⟨GramData.Block032.half0551, GramData.Block032.half0551Geometry, half0551, half0551Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0551_check : check GramData.Block032.half0551 GramData.Block032.half0551Geometry half0551 = true :=
  (Bool.and_eq_true_iff.mp half0551_checked).1
theorem half0551_plan_check : HalfRowSemantics.check GramData.Block032.half0551.rows
    GramData.Block032.half0551Geometry HalfCapacityData.lines half0551Plan = true :=
  (Bool.and_eq_true_iff.mp half0551_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block032
