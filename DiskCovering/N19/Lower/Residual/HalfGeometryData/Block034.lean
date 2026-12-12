module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block034
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block034
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block034
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0^El!9UB=3S92d8LI5*1uzxTB@cfFOEsxb7OQ??:Sy]3dGkN2/h]3pWOx9Lx(%*Hc6VhHzR$2ixE]fB(z0wt%4h6B6H~;vu1Vq3Utl0?GR4?GV04gW^xWJ1H=1,N(CWQd9KmxP(Fc40wHP,/A47oh(NKlA=$A,)i2I/z)E3VcHSjb76&H-2&;_pva[CHJkIH0a_AOj!)AwnVrs2dO!^9MD&U=I%t6+YH@LuJ,LL/3lU5lZ,x[X[3WI^lkRQ!0RrGhDeu3r+MoSxT4zI?OM+0Gv/)h:!u03YGC9KvWHgExwYZwhx7uAPS#DL4*h+Pz#Tki0m84c!OBIPnrRT1QKfsD+n7#YyeasL4pFHKmk+G2S$MeX*2;2K^ddA00l&V3Ys"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0568 : Certificate := decoded.getD 0 defaultCertificate
def half0568Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0569 : Certificate := decoded.getD 1 defaultCertificate
def half0569Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0570 : Certificate := decoded.getD 2 defaultCertificate
def half0570Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0571 : Certificate := decoded.getD 3 defaultCertificate
def half0571Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0572 : Certificate := decoded.getD 4 defaultCertificate
def half0572Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0573 : Certificate := decoded.getD 5 defaultCertificate
def half0573Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0574 : Certificate := decoded.getD 6 defaultCertificate
def half0574Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0575 : Certificate := decoded.getD 7 defaultCertificate
def half0575Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0576 : Certificate := decoded.getD 8 defaultCertificate
def half0576Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0577 : Certificate := decoded.getD 9 defaultCertificate
def half0577Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0578 : Certificate := decoded.getD 10 defaultCertificate
def half0578Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0579 : Certificate := decoded.getD 11 defaultCertificate
def half0579Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0580 : Certificate := decoded.getD 12 defaultCertificate
def half0580Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0581 : Certificate := decoded.getD 13 defaultCertificate
def half0581Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0582 : Certificate := decoded.getD 14 defaultCertificate
def half0582Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0583 : Certificate := decoded.getD 15 defaultCertificate
def half0583Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block034.half0568, GramData.Hexagon.Block034.half0568Geometry, half0568, half0568Plan⟩,
  ⟨GramData.Hexagon.Block034.half0569, GramData.Hexagon.Block034.half0569Geometry, half0569, half0569Plan⟩,
  ⟨GramData.Hexagon.Block034.half0570, GramData.Hexagon.Block034.half0570Geometry, half0570, half0570Plan⟩,
  ⟨GramData.Hexagon.Block034.half0571, GramData.Hexagon.Block034.half0571Geometry, half0571, half0571Plan⟩,
  ⟨GramData.Hexagon.Block034.half0572, GramData.Hexagon.Block034.half0572Geometry, half0572, half0572Plan⟩,
  ⟨GramData.Hexagon.Block034.half0573, GramData.Hexagon.Block034.half0573Geometry, half0573, half0573Plan⟩,
  ⟨GramData.Hexagon.Block034.half0574, GramData.Hexagon.Block034.half0574Geometry, half0574, half0574Plan⟩,
  ⟨GramData.Hexagon.Block034.half0575, GramData.Hexagon.Block034.half0575Geometry, half0575, half0575Plan⟩,
  ⟨GramData.Hexagon.Block034.half0576, GramData.Hexagon.Block034.half0576Geometry, half0576, half0576Plan⟩,
  ⟨GramData.Hexagon.Block034.half0577, GramData.Hexagon.Block034.half0577Geometry, half0577, half0577Plan⟩,
  ⟨GramData.Hexagon.Block034.half0578, GramData.Hexagon.Block034.half0578Geometry, half0578, half0578Plan⟩,
  ⟨GramData.Hexagon.Block034.half0579, GramData.Hexagon.Block034.half0579Geometry, half0579, half0579Plan⟩,
  ⟨GramData.Hexagon.Block034.half0580, GramData.Hexagon.Block034.half0580Geometry, half0580, half0580Plan⟩,
  ⟨GramData.Hexagon.Block034.half0581, GramData.Hexagon.Block034.half0581Geometry, half0581, half0581Plan⟩,
  ⟨GramData.Hexagon.Block034.half0582, GramData.Hexagon.Block034.half0582Geometry, half0582, half0582Plan⟩,
  ⟨GramData.Hexagon.Block034.half0583, GramData.Hexagon.Block034.half0583Geometry, half0583, half0583Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0568_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0568, GramData.Hexagon.Block034.half0568Geometry, half0568, half0568Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0568_check : check GramData.Hexagon.Block034.half0568 GramData.Hexagon.Block034.half0568Geometry half0568 = true :=
  (Bool.and_eq_true_iff.mp half0568_checked).1
theorem half0568_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0568.rows
    GramData.Hexagon.Block034.half0568Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0568Plan = true :=
  (Bool.and_eq_true_iff.mp half0568_checked).2

private theorem half0569_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0569, GramData.Hexagon.Block034.half0569Geometry, half0569, half0569Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0569_check : check GramData.Hexagon.Block034.half0569 GramData.Hexagon.Block034.half0569Geometry half0569 = true :=
  (Bool.and_eq_true_iff.mp half0569_checked).1
theorem half0569_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0569.rows
    GramData.Hexagon.Block034.half0569Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0569Plan = true :=
  (Bool.and_eq_true_iff.mp half0569_checked).2

private theorem half0570_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0570, GramData.Hexagon.Block034.half0570Geometry, half0570, half0570Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0570_check : check GramData.Hexagon.Block034.half0570 GramData.Hexagon.Block034.half0570Geometry half0570 = true :=
  (Bool.and_eq_true_iff.mp half0570_checked).1
theorem half0570_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0570.rows
    GramData.Hexagon.Block034.half0570Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0570Plan = true :=
  (Bool.and_eq_true_iff.mp half0570_checked).2

private theorem half0571_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0571, GramData.Hexagon.Block034.half0571Geometry, half0571, half0571Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0571_check : check GramData.Hexagon.Block034.half0571 GramData.Hexagon.Block034.half0571Geometry half0571 = true :=
  (Bool.and_eq_true_iff.mp half0571_checked).1
theorem half0571_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0571.rows
    GramData.Hexagon.Block034.half0571Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0571Plan = true :=
  (Bool.and_eq_true_iff.mp half0571_checked).2

private theorem half0572_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0572, GramData.Hexagon.Block034.half0572Geometry, half0572, half0572Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0572_check : check GramData.Hexagon.Block034.half0572 GramData.Hexagon.Block034.half0572Geometry half0572 = true :=
  (Bool.and_eq_true_iff.mp half0572_checked).1
theorem half0572_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0572.rows
    GramData.Hexagon.Block034.half0572Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0572Plan = true :=
  (Bool.and_eq_true_iff.mp half0572_checked).2

private theorem half0573_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0573, GramData.Hexagon.Block034.half0573Geometry, half0573, half0573Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0573_check : check GramData.Hexagon.Block034.half0573 GramData.Hexagon.Block034.half0573Geometry half0573 = true :=
  (Bool.and_eq_true_iff.mp half0573_checked).1
theorem half0573_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0573.rows
    GramData.Hexagon.Block034.half0573Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0573Plan = true :=
  (Bool.and_eq_true_iff.mp half0573_checked).2

private theorem half0574_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0574, GramData.Hexagon.Block034.half0574Geometry, half0574, half0574Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0574_check : check GramData.Hexagon.Block034.half0574 GramData.Hexagon.Block034.half0574Geometry half0574 = true :=
  (Bool.and_eq_true_iff.mp half0574_checked).1
theorem half0574_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0574.rows
    GramData.Hexagon.Block034.half0574Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0574Plan = true :=
  (Bool.and_eq_true_iff.mp half0574_checked).2

private theorem half0575_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0575, GramData.Hexagon.Block034.half0575Geometry, half0575, half0575Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0575_check : check GramData.Hexagon.Block034.half0575 GramData.Hexagon.Block034.half0575Geometry half0575 = true :=
  (Bool.and_eq_true_iff.mp half0575_checked).1
theorem half0575_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0575.rows
    GramData.Hexagon.Block034.half0575Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0575Plan = true :=
  (Bool.and_eq_true_iff.mp half0575_checked).2

private theorem half0576_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0576, GramData.Hexagon.Block034.half0576Geometry, half0576, half0576Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0576_check : check GramData.Hexagon.Block034.half0576 GramData.Hexagon.Block034.half0576Geometry half0576 = true :=
  (Bool.and_eq_true_iff.mp half0576_checked).1
theorem half0576_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0576.rows
    GramData.Hexagon.Block034.half0576Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0576Plan = true :=
  (Bool.and_eq_true_iff.mp half0576_checked).2

private theorem half0577_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0577, GramData.Hexagon.Block034.half0577Geometry, half0577, half0577Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0577_check : check GramData.Hexagon.Block034.half0577 GramData.Hexagon.Block034.half0577Geometry half0577 = true :=
  (Bool.and_eq_true_iff.mp half0577_checked).1
theorem half0577_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0577.rows
    GramData.Hexagon.Block034.half0577Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0577Plan = true :=
  (Bool.and_eq_true_iff.mp half0577_checked).2

private theorem half0578_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0578, GramData.Hexagon.Block034.half0578Geometry, half0578, half0578Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0578_check : check GramData.Hexagon.Block034.half0578 GramData.Hexagon.Block034.half0578Geometry half0578 = true :=
  (Bool.and_eq_true_iff.mp half0578_checked).1
theorem half0578_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0578.rows
    GramData.Hexagon.Block034.half0578Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0578Plan = true :=
  (Bool.and_eq_true_iff.mp half0578_checked).2

private theorem half0579_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0579, GramData.Hexagon.Block034.half0579Geometry, half0579, half0579Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0579_check : check GramData.Hexagon.Block034.half0579 GramData.Hexagon.Block034.half0579Geometry half0579 = true :=
  (Bool.and_eq_true_iff.mp half0579_checked).1
theorem half0579_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0579.rows
    GramData.Hexagon.Block034.half0579Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0579Plan = true :=
  (Bool.and_eq_true_iff.mp half0579_checked).2

private theorem half0580_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0580, GramData.Hexagon.Block034.half0580Geometry, half0580, half0580Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0580_check : check GramData.Hexagon.Block034.half0580 GramData.Hexagon.Block034.half0580Geometry half0580 = true :=
  (Bool.and_eq_true_iff.mp half0580_checked).1
theorem half0580_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0580.rows
    GramData.Hexagon.Block034.half0580Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0580Plan = true :=
  (Bool.and_eq_true_iff.mp half0580_checked).2

private theorem half0581_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0581, GramData.Hexagon.Block034.half0581Geometry, half0581, half0581Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0581_check : check GramData.Hexagon.Block034.half0581 GramData.Hexagon.Block034.half0581Geometry half0581 = true :=
  (Bool.and_eq_true_iff.mp half0581_checked).1
theorem half0581_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0581.rows
    GramData.Hexagon.Block034.half0581Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0581Plan = true :=
  (Bool.and_eq_true_iff.mp half0581_checked).2

private theorem half0582_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0582, GramData.Hexagon.Block034.half0582Geometry, half0582, half0582Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0582_check : check GramData.Hexagon.Block034.half0582 GramData.Hexagon.Block034.half0582Geometry half0582 = true :=
  (Bool.and_eq_true_iff.mp half0582_checked).1
theorem half0582_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0582.rows
    GramData.Hexagon.Block034.half0582Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0582Plan = true :=
  (Bool.and_eq_true_iff.mp half0582_checked).2

private theorem half0583_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block034.half0583, GramData.Hexagon.Block034.half0583Geometry, half0583, half0583Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0583_check : check GramData.Hexagon.Block034.half0583 GramData.Hexagon.Block034.half0583Geometry half0583 = true :=
  (Bool.and_eq_true_iff.mp half0583_checked).1
theorem half0583_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block034.half0583.rows
    GramData.Hexagon.Block034.half0583Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0583Plan = true :=
  (Bool.and_eq_true_iff.mp half0583_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block034
