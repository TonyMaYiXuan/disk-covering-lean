module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block033
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block033
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block033
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy9UK_4Ml~NELI5-0m:)m_w[)UX=gj&EI;ZNPK!+^*0AwgcMxR8WMjfHQQ54lc4vg0:07BD!Wd:5FlP.Trmc7yyEF24C1u+2/f8jzRq9,5$0-PONASwppExwYbwhw[qAPTQTB@s$VX:_O~%PTfQ0dqhAb[9AIqpV)U8UZl@5==M4fCNSaEUeiJ08_t5#05ayy.hi~XQl!&WC2y_-tqiXD[*BCg1$T.fC[BKR7eCB#Cs+Hrdux60%d0YAMR=;00I8,$aeyzH_y8#u~=5XnI$J[=ZICtPXVJYh61N#05T8/X8xvn:bL+oJRm9tWuOy5/&d@s@]ajQ.OrbysO7STx~7KgD3e(8enVDVq.YPypaxy?70%;)!~iE0Z~-((QxFvc%1vi9#ec*g5s(E_Od!Gp@-NFO%FU4);zIV-OUc;:0smS"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0552 : Certificate := decoded.getD 0 defaultCertificate
def half0552Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0553 : Certificate := decoded.getD 1 defaultCertificate
def half0553Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0554 : Certificate := decoded.getD 2 defaultCertificate
def half0554Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0555 : Certificate := decoded.getD 3 defaultCertificate
def half0555Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0556 : Certificate := decoded.getD 4 defaultCertificate
def half0556Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0557 : Certificate := decoded.getD 5 defaultCertificate
def half0557Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0558 : Certificate := decoded.getD 6 defaultCertificate
def half0558Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0559 : Certificate := decoded.getD 7 defaultCertificate
def half0559Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0560 : Certificate := decoded.getD 8 defaultCertificate
def half0560Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0561 : Certificate := decoded.getD 9 defaultCertificate
def half0561Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0562 : Certificate := decoded.getD 10 defaultCertificate
def half0562Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0563 : Certificate := decoded.getD 11 defaultCertificate
def half0563Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0564 : Certificate := decoded.getD 12 defaultCertificate
def half0564Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0565 : Certificate := decoded.getD 13 defaultCertificate
def half0565Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0566 : Certificate := decoded.getD 14 defaultCertificate
def half0566Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0567 : Certificate := decoded.getD 15 defaultCertificate
def half0567Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block033.half0552, GramData.Hexagon.Block033.half0552Geometry, half0552, half0552Plan⟩,
  ⟨GramData.Hexagon.Block033.half0553, GramData.Hexagon.Block033.half0553Geometry, half0553, half0553Plan⟩,
  ⟨GramData.Hexagon.Block033.half0554, GramData.Hexagon.Block033.half0554Geometry, half0554, half0554Plan⟩,
  ⟨GramData.Hexagon.Block033.half0555, GramData.Hexagon.Block033.half0555Geometry, half0555, half0555Plan⟩,
  ⟨GramData.Hexagon.Block033.half0556, GramData.Hexagon.Block033.half0556Geometry, half0556, half0556Plan⟩,
  ⟨GramData.Hexagon.Block033.half0557, GramData.Hexagon.Block033.half0557Geometry, half0557, half0557Plan⟩,
  ⟨GramData.Hexagon.Block033.half0558, GramData.Hexagon.Block033.half0558Geometry, half0558, half0558Plan⟩,
  ⟨GramData.Hexagon.Block033.half0559, GramData.Hexagon.Block033.half0559Geometry, half0559, half0559Plan⟩,
  ⟨GramData.Hexagon.Block033.half0560, GramData.Hexagon.Block033.half0560Geometry, half0560, half0560Plan⟩,
  ⟨GramData.Hexagon.Block033.half0561, GramData.Hexagon.Block033.half0561Geometry, half0561, half0561Plan⟩,
  ⟨GramData.Hexagon.Block033.half0562, GramData.Hexagon.Block033.half0562Geometry, half0562, half0562Plan⟩,
  ⟨GramData.Hexagon.Block033.half0563, GramData.Hexagon.Block033.half0563Geometry, half0563, half0563Plan⟩,
  ⟨GramData.Hexagon.Block033.half0564, GramData.Hexagon.Block033.half0564Geometry, half0564, half0564Plan⟩,
  ⟨GramData.Hexagon.Block033.half0565, GramData.Hexagon.Block033.half0565Geometry, half0565, half0565Plan⟩,
  ⟨GramData.Hexagon.Block033.half0566, GramData.Hexagon.Block033.half0566Geometry, half0566, half0566Plan⟩,
  ⟨GramData.Hexagon.Block033.half0567, GramData.Hexagon.Block033.half0567Geometry, half0567, half0567Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0552_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0552, GramData.Hexagon.Block033.half0552Geometry, half0552, half0552Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0552_check : check GramData.Hexagon.Block033.half0552 GramData.Hexagon.Block033.half0552Geometry half0552 = true :=
  (Bool.and_eq_true_iff.mp half0552_checked).1
theorem half0552_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0552.rows
    GramData.Hexagon.Block033.half0552Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0552Plan = true :=
  (Bool.and_eq_true_iff.mp half0552_checked).2

private theorem half0553_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0553, GramData.Hexagon.Block033.half0553Geometry, half0553, half0553Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0553_check : check GramData.Hexagon.Block033.half0553 GramData.Hexagon.Block033.half0553Geometry half0553 = true :=
  (Bool.and_eq_true_iff.mp half0553_checked).1
theorem half0553_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0553.rows
    GramData.Hexagon.Block033.half0553Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0553Plan = true :=
  (Bool.and_eq_true_iff.mp half0553_checked).2

private theorem half0554_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0554, GramData.Hexagon.Block033.half0554Geometry, half0554, half0554Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0554_check : check GramData.Hexagon.Block033.half0554 GramData.Hexagon.Block033.half0554Geometry half0554 = true :=
  (Bool.and_eq_true_iff.mp half0554_checked).1
theorem half0554_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0554.rows
    GramData.Hexagon.Block033.half0554Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0554Plan = true :=
  (Bool.and_eq_true_iff.mp half0554_checked).2

private theorem half0555_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0555, GramData.Hexagon.Block033.half0555Geometry, half0555, half0555Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0555_check : check GramData.Hexagon.Block033.half0555 GramData.Hexagon.Block033.half0555Geometry half0555 = true :=
  (Bool.and_eq_true_iff.mp half0555_checked).1
theorem half0555_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0555.rows
    GramData.Hexagon.Block033.half0555Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0555Plan = true :=
  (Bool.and_eq_true_iff.mp half0555_checked).2

private theorem half0556_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0556, GramData.Hexagon.Block033.half0556Geometry, half0556, half0556Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0556_check : check GramData.Hexagon.Block033.half0556 GramData.Hexagon.Block033.half0556Geometry half0556 = true :=
  (Bool.and_eq_true_iff.mp half0556_checked).1
theorem half0556_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0556.rows
    GramData.Hexagon.Block033.half0556Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0556Plan = true :=
  (Bool.and_eq_true_iff.mp half0556_checked).2

private theorem half0557_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0557, GramData.Hexagon.Block033.half0557Geometry, half0557, half0557Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0557_check : check GramData.Hexagon.Block033.half0557 GramData.Hexagon.Block033.half0557Geometry half0557 = true :=
  (Bool.and_eq_true_iff.mp half0557_checked).1
theorem half0557_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0557.rows
    GramData.Hexagon.Block033.half0557Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0557Plan = true :=
  (Bool.and_eq_true_iff.mp half0557_checked).2

private theorem half0558_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0558, GramData.Hexagon.Block033.half0558Geometry, half0558, half0558Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0558_check : check GramData.Hexagon.Block033.half0558 GramData.Hexagon.Block033.half0558Geometry half0558 = true :=
  (Bool.and_eq_true_iff.mp half0558_checked).1
theorem half0558_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0558.rows
    GramData.Hexagon.Block033.half0558Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0558Plan = true :=
  (Bool.and_eq_true_iff.mp half0558_checked).2

private theorem half0559_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0559, GramData.Hexagon.Block033.half0559Geometry, half0559, half0559Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0559_check : check GramData.Hexagon.Block033.half0559 GramData.Hexagon.Block033.half0559Geometry half0559 = true :=
  (Bool.and_eq_true_iff.mp half0559_checked).1
theorem half0559_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0559.rows
    GramData.Hexagon.Block033.half0559Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0559Plan = true :=
  (Bool.and_eq_true_iff.mp half0559_checked).2

private theorem half0560_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0560, GramData.Hexagon.Block033.half0560Geometry, half0560, half0560Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0560_check : check GramData.Hexagon.Block033.half0560 GramData.Hexagon.Block033.half0560Geometry half0560 = true :=
  (Bool.and_eq_true_iff.mp half0560_checked).1
theorem half0560_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0560.rows
    GramData.Hexagon.Block033.half0560Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0560Plan = true :=
  (Bool.and_eq_true_iff.mp half0560_checked).2

private theorem half0561_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0561, GramData.Hexagon.Block033.half0561Geometry, half0561, half0561Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0561_check : check GramData.Hexagon.Block033.half0561 GramData.Hexagon.Block033.half0561Geometry half0561 = true :=
  (Bool.and_eq_true_iff.mp half0561_checked).1
theorem half0561_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0561.rows
    GramData.Hexagon.Block033.half0561Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0561Plan = true :=
  (Bool.and_eq_true_iff.mp half0561_checked).2

private theorem half0562_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0562, GramData.Hexagon.Block033.half0562Geometry, half0562, half0562Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0562_check : check GramData.Hexagon.Block033.half0562 GramData.Hexagon.Block033.half0562Geometry half0562 = true :=
  (Bool.and_eq_true_iff.mp half0562_checked).1
theorem half0562_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0562.rows
    GramData.Hexagon.Block033.half0562Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0562Plan = true :=
  (Bool.and_eq_true_iff.mp half0562_checked).2

private theorem half0563_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0563, GramData.Hexagon.Block033.half0563Geometry, half0563, half0563Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0563_check : check GramData.Hexagon.Block033.half0563 GramData.Hexagon.Block033.half0563Geometry half0563 = true :=
  (Bool.and_eq_true_iff.mp half0563_checked).1
theorem half0563_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0563.rows
    GramData.Hexagon.Block033.half0563Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0563Plan = true :=
  (Bool.and_eq_true_iff.mp half0563_checked).2

private theorem half0564_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0564, GramData.Hexagon.Block033.half0564Geometry, half0564, half0564Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0564_check : check GramData.Hexagon.Block033.half0564 GramData.Hexagon.Block033.half0564Geometry half0564 = true :=
  (Bool.and_eq_true_iff.mp half0564_checked).1
theorem half0564_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0564.rows
    GramData.Hexagon.Block033.half0564Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0564Plan = true :=
  (Bool.and_eq_true_iff.mp half0564_checked).2

private theorem half0565_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0565, GramData.Hexagon.Block033.half0565Geometry, half0565, half0565Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0565_check : check GramData.Hexagon.Block033.half0565 GramData.Hexagon.Block033.half0565Geometry half0565 = true :=
  (Bool.and_eq_true_iff.mp half0565_checked).1
theorem half0565_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0565.rows
    GramData.Hexagon.Block033.half0565Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0565Plan = true :=
  (Bool.and_eq_true_iff.mp half0565_checked).2

private theorem half0566_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0566, GramData.Hexagon.Block033.half0566Geometry, half0566, half0566Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0566_check : check GramData.Hexagon.Block033.half0566 GramData.Hexagon.Block033.half0566Geometry half0566 = true :=
  (Bool.and_eq_true_iff.mp half0566_checked).1
theorem half0566_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0566.rows
    GramData.Hexagon.Block033.half0566Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0566Plan = true :=
  (Bool.and_eq_true_iff.mp half0566_checked).2

private theorem half0567_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block033.half0567, GramData.Hexagon.Block033.half0567Geometry, half0567, half0567Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0567_check : check GramData.Hexagon.Block033.half0567 GramData.Hexagon.Block033.half0567Geometry half0567 = true :=
  (Bool.and_eq_true_iff.mp half0567_checked).1
theorem half0567_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block033.half0567.rows
    GramData.Hexagon.Block033.half0567Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0567Plan = true :=
  (Bool.and_eq_true_iff.mp half0567_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block033
