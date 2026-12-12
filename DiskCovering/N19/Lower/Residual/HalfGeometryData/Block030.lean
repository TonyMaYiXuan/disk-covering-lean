module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block030
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block030
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block030
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(1@A/%9UL1OMPnZxLI5-0m:)m_x%Dsr?$Yp5$T/yNvJ*;F00voE%c-qpxNM3Wd6ea?gG+Yn?@HjqItB(?6@YOJW0t+r6D%AHHbUV60AKqnP[]r=ZXhae%3/bb8D6jZ@OsIgtg,-A.-mw+g$RfcMf?Zi5i.[EA@WcZ0_^HX%S(Tg+qr!MdInwa1y0]9WFRLDh/EK1#05xD%s?BPEgX0,u,XRW#/sR[=lBv0[14:i1RCz5)&MFb0Z^^zt*9W#t6?XE8tyZB04gK^Q6M1J2oOjC3&k*lS]teJ4PADyTLFo;34^nsgbkwt04fj@f&!p!0aegJ+JOW:w#JKD603Ch0IA"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0504 : Certificate := decoded.getD 0 defaultCertificate
def half0504Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0505 : Certificate := decoded.getD 1 defaultCertificate
def half0505Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0506 : Certificate := decoded.getD 2 defaultCertificate
def half0506Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0507 : Certificate := decoded.getD 3 defaultCertificate
def half0507Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0508 : Certificate := decoded.getD 4 defaultCertificate
def half0508Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0509 : Certificate := decoded.getD 5 defaultCertificate
def half0509Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0510 : Certificate := decoded.getD 6 defaultCertificate
def half0510Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0511 : Certificate := decoded.getD 7 defaultCertificate
def half0511Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0512 : Certificate := decoded.getD 8 defaultCertificate
def half0512Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0513 : Certificate := decoded.getD 9 defaultCertificate
def half0513Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0514 : Certificate := decoded.getD 10 defaultCertificate
def half0514Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0515 : Certificate := decoded.getD 11 defaultCertificate
def half0515Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0516 : Certificate := decoded.getD 12 defaultCertificate
def half0516Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0517 : Certificate := decoded.getD 13 defaultCertificate
def half0517Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0518 : Certificate := decoded.getD 14 defaultCertificate
def half0518Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0519 : Certificate := decoded.getD 15 defaultCertificate
def half0519Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block030.half0504, GramData.Hexagon.Block030.half0504Geometry, half0504, half0504Plan⟩,
  ⟨GramData.Hexagon.Block030.half0505, GramData.Hexagon.Block030.half0505Geometry, half0505, half0505Plan⟩,
  ⟨GramData.Hexagon.Block030.half0506, GramData.Hexagon.Block030.half0506Geometry, half0506, half0506Plan⟩,
  ⟨GramData.Hexagon.Block030.half0507, GramData.Hexagon.Block030.half0507Geometry, half0507, half0507Plan⟩,
  ⟨GramData.Hexagon.Block030.half0508, GramData.Hexagon.Block030.half0508Geometry, half0508, half0508Plan⟩,
  ⟨GramData.Hexagon.Block030.half0509, GramData.Hexagon.Block030.half0509Geometry, half0509, half0509Plan⟩,
  ⟨GramData.Hexagon.Block030.half0510, GramData.Hexagon.Block030.half0510Geometry, half0510, half0510Plan⟩,
  ⟨GramData.Hexagon.Block030.half0511, GramData.Hexagon.Block030.half0511Geometry, half0511, half0511Plan⟩,
  ⟨GramData.Hexagon.Block030.half0512, GramData.Hexagon.Block030.half0512Geometry, half0512, half0512Plan⟩,
  ⟨GramData.Hexagon.Block030.half0513, GramData.Hexagon.Block030.half0513Geometry, half0513, half0513Plan⟩,
  ⟨GramData.Hexagon.Block030.half0514, GramData.Hexagon.Block030.half0514Geometry, half0514, half0514Plan⟩,
  ⟨GramData.Hexagon.Block030.half0515, GramData.Hexagon.Block030.half0515Geometry, half0515, half0515Plan⟩,
  ⟨GramData.Hexagon.Block030.half0516, GramData.Hexagon.Block030.half0516Geometry, half0516, half0516Plan⟩,
  ⟨GramData.Hexagon.Block030.half0517, GramData.Hexagon.Block030.half0517Geometry, half0517, half0517Plan⟩,
  ⟨GramData.Hexagon.Block030.half0518, GramData.Hexagon.Block030.half0518Geometry, half0518, half0518Plan⟩,
  ⟨GramData.Hexagon.Block030.half0519, GramData.Hexagon.Block030.half0519Geometry, half0519, half0519Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0504_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0504, GramData.Hexagon.Block030.half0504Geometry, half0504, half0504Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0504_check : check GramData.Hexagon.Block030.half0504 GramData.Hexagon.Block030.half0504Geometry half0504 = true :=
  (Bool.and_eq_true_iff.mp half0504_checked).1
theorem half0504_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0504.rows
    GramData.Hexagon.Block030.half0504Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0504Plan = true :=
  (Bool.and_eq_true_iff.mp half0504_checked).2

private theorem half0505_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0505, GramData.Hexagon.Block030.half0505Geometry, half0505, half0505Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0505_check : check GramData.Hexagon.Block030.half0505 GramData.Hexagon.Block030.half0505Geometry half0505 = true :=
  (Bool.and_eq_true_iff.mp half0505_checked).1
theorem half0505_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0505.rows
    GramData.Hexagon.Block030.half0505Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0505Plan = true :=
  (Bool.and_eq_true_iff.mp half0505_checked).2

private theorem half0506_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0506, GramData.Hexagon.Block030.half0506Geometry, half0506, half0506Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0506_check : check GramData.Hexagon.Block030.half0506 GramData.Hexagon.Block030.half0506Geometry half0506 = true :=
  (Bool.and_eq_true_iff.mp half0506_checked).1
theorem half0506_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0506.rows
    GramData.Hexagon.Block030.half0506Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0506Plan = true :=
  (Bool.and_eq_true_iff.mp half0506_checked).2

private theorem half0507_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0507, GramData.Hexagon.Block030.half0507Geometry, half0507, half0507Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0507_check : check GramData.Hexagon.Block030.half0507 GramData.Hexagon.Block030.half0507Geometry half0507 = true :=
  (Bool.and_eq_true_iff.mp half0507_checked).1
theorem half0507_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0507.rows
    GramData.Hexagon.Block030.half0507Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0507Plan = true :=
  (Bool.and_eq_true_iff.mp half0507_checked).2

private theorem half0508_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0508, GramData.Hexagon.Block030.half0508Geometry, half0508, half0508Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0508_check : check GramData.Hexagon.Block030.half0508 GramData.Hexagon.Block030.half0508Geometry half0508 = true :=
  (Bool.and_eq_true_iff.mp half0508_checked).1
theorem half0508_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0508.rows
    GramData.Hexagon.Block030.half0508Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0508Plan = true :=
  (Bool.and_eq_true_iff.mp half0508_checked).2

private theorem half0509_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0509, GramData.Hexagon.Block030.half0509Geometry, half0509, half0509Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0509_check : check GramData.Hexagon.Block030.half0509 GramData.Hexagon.Block030.half0509Geometry half0509 = true :=
  (Bool.and_eq_true_iff.mp half0509_checked).1
theorem half0509_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0509.rows
    GramData.Hexagon.Block030.half0509Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0509Plan = true :=
  (Bool.and_eq_true_iff.mp half0509_checked).2

private theorem half0510_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0510, GramData.Hexagon.Block030.half0510Geometry, half0510, half0510Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0510_check : check GramData.Hexagon.Block030.half0510 GramData.Hexagon.Block030.half0510Geometry half0510 = true :=
  (Bool.and_eq_true_iff.mp half0510_checked).1
theorem half0510_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0510.rows
    GramData.Hexagon.Block030.half0510Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0510Plan = true :=
  (Bool.and_eq_true_iff.mp half0510_checked).2

private theorem half0511_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0511, GramData.Hexagon.Block030.half0511Geometry, half0511, half0511Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0511_check : check GramData.Hexagon.Block030.half0511 GramData.Hexagon.Block030.half0511Geometry half0511 = true :=
  (Bool.and_eq_true_iff.mp half0511_checked).1
theorem half0511_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0511.rows
    GramData.Hexagon.Block030.half0511Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0511Plan = true :=
  (Bool.and_eq_true_iff.mp half0511_checked).2

private theorem half0512_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0512, GramData.Hexagon.Block030.half0512Geometry, half0512, half0512Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0512_check : check GramData.Hexagon.Block030.half0512 GramData.Hexagon.Block030.half0512Geometry half0512 = true :=
  (Bool.and_eq_true_iff.mp half0512_checked).1
theorem half0512_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0512.rows
    GramData.Hexagon.Block030.half0512Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0512Plan = true :=
  (Bool.and_eq_true_iff.mp half0512_checked).2

private theorem half0513_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0513, GramData.Hexagon.Block030.half0513Geometry, half0513, half0513Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0513_check : check GramData.Hexagon.Block030.half0513 GramData.Hexagon.Block030.half0513Geometry half0513 = true :=
  (Bool.and_eq_true_iff.mp half0513_checked).1
theorem half0513_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0513.rows
    GramData.Hexagon.Block030.half0513Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0513Plan = true :=
  (Bool.and_eq_true_iff.mp half0513_checked).2

private theorem half0514_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0514, GramData.Hexagon.Block030.half0514Geometry, half0514, half0514Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0514_check : check GramData.Hexagon.Block030.half0514 GramData.Hexagon.Block030.half0514Geometry half0514 = true :=
  (Bool.and_eq_true_iff.mp half0514_checked).1
theorem half0514_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0514.rows
    GramData.Hexagon.Block030.half0514Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0514Plan = true :=
  (Bool.and_eq_true_iff.mp half0514_checked).2

private theorem half0515_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0515, GramData.Hexagon.Block030.half0515Geometry, half0515, half0515Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0515_check : check GramData.Hexagon.Block030.half0515 GramData.Hexagon.Block030.half0515Geometry half0515 = true :=
  (Bool.and_eq_true_iff.mp half0515_checked).1
theorem half0515_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0515.rows
    GramData.Hexagon.Block030.half0515Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0515Plan = true :=
  (Bool.and_eq_true_iff.mp half0515_checked).2

private theorem half0516_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0516, GramData.Hexagon.Block030.half0516Geometry, half0516, half0516Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0516_check : check GramData.Hexagon.Block030.half0516 GramData.Hexagon.Block030.half0516Geometry half0516 = true :=
  (Bool.and_eq_true_iff.mp half0516_checked).1
theorem half0516_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0516.rows
    GramData.Hexagon.Block030.half0516Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0516Plan = true :=
  (Bool.and_eq_true_iff.mp half0516_checked).2

private theorem half0517_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0517, GramData.Hexagon.Block030.half0517Geometry, half0517, half0517Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0517_check : check GramData.Hexagon.Block030.half0517 GramData.Hexagon.Block030.half0517Geometry half0517 = true :=
  (Bool.and_eq_true_iff.mp half0517_checked).1
theorem half0517_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0517.rows
    GramData.Hexagon.Block030.half0517Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0517Plan = true :=
  (Bool.and_eq_true_iff.mp half0517_checked).2

private theorem half0518_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0518, GramData.Hexagon.Block030.half0518Geometry, half0518, half0518Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0518_check : check GramData.Hexagon.Block030.half0518 GramData.Hexagon.Block030.half0518Geometry half0518 = true :=
  (Bool.and_eq_true_iff.mp half0518_checked).1
theorem half0518_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0518.rows
    GramData.Hexagon.Block030.half0518Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0518Plan = true :=
  (Bool.and_eq_true_iff.mp half0518_checked).2

private theorem half0519_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block030.half0519, GramData.Hexagon.Block030.half0519Geometry, half0519, half0519Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0519_check : check GramData.Hexagon.Block030.half0519 GramData.Hexagon.Block030.half0519Geometry half0519 = true :=
  (Bool.and_eq_true_iff.mp half0519_checked).1
theorem half0519_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block030.half0519.rows
    GramData.Hexagon.Block030.half0519Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0519Plan = true :=
  (Bool.and_eq_true_iff.mp half0519_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block030
