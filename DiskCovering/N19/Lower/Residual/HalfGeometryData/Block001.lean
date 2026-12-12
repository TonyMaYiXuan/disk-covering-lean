module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block001
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block001
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block001
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92y1#cQzj#G5^C*Fn:S/cCI7YoBEmQ$T/yMWG&060I#yMDmiRmcT~Z.Dp~s-G*Z?]L6S]p%ZmSquXKfEgMn-iQ~)$(rdd!00%d0YKkjQNFaQ?,D2H$/;BCSer8)j*yf/9F6ToQ8A%Lmb5Eq03pl$#vXeVL.Y:c!5D!mn@SRjmmeJ!yYRnq^lR7;aFIs@5GFQ:Tltb5c/0,[[5i2#D20j=v@%FU3LHp2u[18fbz1vpbI,%3ZEO$q:IaY0._+&n,6Ob~Td1QEbg7=M,Y:41W-0Kir%"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0022 : Certificate := decoded.getD 0 defaultCertificate
def half0022Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0023 : Certificate := decoded.getD 1 defaultCertificate
def half0023Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0024 : Certificate := decoded.getD 2 defaultCertificate
def half0024Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0025 : Certificate := decoded.getD 3 defaultCertificate
def half0025Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0026 : Certificate := decoded.getD 4 defaultCertificate
def half0026Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0027 : Certificate := decoded.getD 5 defaultCertificate
def half0027Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0028 : Certificate := decoded.getD 6 defaultCertificate
def half0028Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0029 : Certificate := decoded.getD 7 defaultCertificate
def half0029Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0030 : Certificate := decoded.getD 8 defaultCertificate
def half0030Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0031 : Certificate := decoded.getD 9 defaultCertificate
def half0031Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0032 : Certificate := decoded.getD 10 defaultCertificate
def half0032Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0033 : Certificate := decoded.getD 11 defaultCertificate
def half0033Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0034 : Certificate := decoded.getD 12 defaultCertificate
def half0034Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0035 : Certificate := decoded.getD 13 defaultCertificate
def half0035Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0036 : Certificate := decoded.getD 14 defaultCertificate
def half0036Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0037 : Certificate := decoded.getD 15 defaultCertificate
def half0037Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block001.half0022, GramData.Hexagon.Block001.half0022Geometry, half0022, half0022Plan⟩,
  ⟨GramData.Hexagon.Block001.half0023, GramData.Hexagon.Block001.half0023Geometry, half0023, half0023Plan⟩,
  ⟨GramData.Hexagon.Block001.half0024, GramData.Hexagon.Block001.half0024Geometry, half0024, half0024Plan⟩,
  ⟨GramData.Hexagon.Block001.half0025, GramData.Hexagon.Block001.half0025Geometry, half0025, half0025Plan⟩,
  ⟨GramData.Hexagon.Block001.half0026, GramData.Hexagon.Block001.half0026Geometry, half0026, half0026Plan⟩,
  ⟨GramData.Hexagon.Block001.half0027, GramData.Hexagon.Block001.half0027Geometry, half0027, half0027Plan⟩,
  ⟨GramData.Hexagon.Block001.half0028, GramData.Hexagon.Block001.half0028Geometry, half0028, half0028Plan⟩,
  ⟨GramData.Hexagon.Block001.half0029, GramData.Hexagon.Block001.half0029Geometry, half0029, half0029Plan⟩,
  ⟨GramData.Hexagon.Block001.half0030, GramData.Hexagon.Block001.half0030Geometry, half0030, half0030Plan⟩,
  ⟨GramData.Hexagon.Block001.half0031, GramData.Hexagon.Block001.half0031Geometry, half0031, half0031Plan⟩,
  ⟨GramData.Hexagon.Block001.half0032, GramData.Hexagon.Block001.half0032Geometry, half0032, half0032Plan⟩,
  ⟨GramData.Hexagon.Block001.half0033, GramData.Hexagon.Block001.half0033Geometry, half0033, half0033Plan⟩,
  ⟨GramData.Hexagon.Block001.half0034, GramData.Hexagon.Block001.half0034Geometry, half0034, half0034Plan⟩,
  ⟨GramData.Hexagon.Block001.half0035, GramData.Hexagon.Block001.half0035Geometry, half0035, half0035Plan⟩,
  ⟨GramData.Hexagon.Block001.half0036, GramData.Hexagon.Block001.half0036Geometry, half0036, half0036Plan⟩,
  ⟨GramData.Hexagon.Block001.half0037, GramData.Hexagon.Block001.half0037Geometry, half0037, half0037Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0022_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0022, GramData.Hexagon.Block001.half0022Geometry, half0022, half0022Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0022_check : check GramData.Hexagon.Block001.half0022 GramData.Hexagon.Block001.half0022Geometry half0022 = true :=
  (Bool.and_eq_true_iff.mp half0022_checked).1
theorem half0022_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0022.rows
    GramData.Hexagon.Block001.half0022Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0022Plan = true :=
  (Bool.and_eq_true_iff.mp half0022_checked).2

private theorem half0023_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0023, GramData.Hexagon.Block001.half0023Geometry, half0023, half0023Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0023_check : check GramData.Hexagon.Block001.half0023 GramData.Hexagon.Block001.half0023Geometry half0023 = true :=
  (Bool.and_eq_true_iff.mp half0023_checked).1
theorem half0023_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0023.rows
    GramData.Hexagon.Block001.half0023Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0023Plan = true :=
  (Bool.and_eq_true_iff.mp half0023_checked).2

private theorem half0024_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0024, GramData.Hexagon.Block001.half0024Geometry, half0024, half0024Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0024_check : check GramData.Hexagon.Block001.half0024 GramData.Hexagon.Block001.half0024Geometry half0024 = true :=
  (Bool.and_eq_true_iff.mp half0024_checked).1
theorem half0024_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0024.rows
    GramData.Hexagon.Block001.half0024Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0024Plan = true :=
  (Bool.and_eq_true_iff.mp half0024_checked).2

private theorem half0025_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0025, GramData.Hexagon.Block001.half0025Geometry, half0025, half0025Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0025_check : check GramData.Hexagon.Block001.half0025 GramData.Hexagon.Block001.half0025Geometry half0025 = true :=
  (Bool.and_eq_true_iff.mp half0025_checked).1
theorem half0025_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0025.rows
    GramData.Hexagon.Block001.half0025Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0025Plan = true :=
  (Bool.and_eq_true_iff.mp half0025_checked).2

private theorem half0026_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0026, GramData.Hexagon.Block001.half0026Geometry, half0026, half0026Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0026_check : check GramData.Hexagon.Block001.half0026 GramData.Hexagon.Block001.half0026Geometry half0026 = true :=
  (Bool.and_eq_true_iff.mp half0026_checked).1
theorem half0026_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0026.rows
    GramData.Hexagon.Block001.half0026Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0026Plan = true :=
  (Bool.and_eq_true_iff.mp half0026_checked).2

private theorem half0027_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0027, GramData.Hexagon.Block001.half0027Geometry, half0027, half0027Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0027_check : check GramData.Hexagon.Block001.half0027 GramData.Hexagon.Block001.half0027Geometry half0027 = true :=
  (Bool.and_eq_true_iff.mp half0027_checked).1
theorem half0027_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0027.rows
    GramData.Hexagon.Block001.half0027Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0027Plan = true :=
  (Bool.and_eq_true_iff.mp half0027_checked).2

private theorem half0028_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0028, GramData.Hexagon.Block001.half0028Geometry, half0028, half0028Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0028_check : check GramData.Hexagon.Block001.half0028 GramData.Hexagon.Block001.half0028Geometry half0028 = true :=
  (Bool.and_eq_true_iff.mp half0028_checked).1
theorem half0028_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0028.rows
    GramData.Hexagon.Block001.half0028Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0028Plan = true :=
  (Bool.and_eq_true_iff.mp half0028_checked).2

private theorem half0029_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0029, GramData.Hexagon.Block001.half0029Geometry, half0029, half0029Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0029_check : check GramData.Hexagon.Block001.half0029 GramData.Hexagon.Block001.half0029Geometry half0029 = true :=
  (Bool.and_eq_true_iff.mp half0029_checked).1
theorem half0029_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0029.rows
    GramData.Hexagon.Block001.half0029Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0029Plan = true :=
  (Bool.and_eq_true_iff.mp half0029_checked).2

private theorem half0030_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0030, GramData.Hexagon.Block001.half0030Geometry, half0030, half0030Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0030_check : check GramData.Hexagon.Block001.half0030 GramData.Hexagon.Block001.half0030Geometry half0030 = true :=
  (Bool.and_eq_true_iff.mp half0030_checked).1
theorem half0030_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0030.rows
    GramData.Hexagon.Block001.half0030Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0030Plan = true :=
  (Bool.and_eq_true_iff.mp half0030_checked).2

private theorem half0031_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0031, GramData.Hexagon.Block001.half0031Geometry, half0031, half0031Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0031_check : check GramData.Hexagon.Block001.half0031 GramData.Hexagon.Block001.half0031Geometry half0031 = true :=
  (Bool.and_eq_true_iff.mp half0031_checked).1
theorem half0031_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0031.rows
    GramData.Hexagon.Block001.half0031Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0031Plan = true :=
  (Bool.and_eq_true_iff.mp half0031_checked).2

private theorem half0032_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0032, GramData.Hexagon.Block001.half0032Geometry, half0032, half0032Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0032_check : check GramData.Hexagon.Block001.half0032 GramData.Hexagon.Block001.half0032Geometry half0032 = true :=
  (Bool.and_eq_true_iff.mp half0032_checked).1
theorem half0032_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0032.rows
    GramData.Hexagon.Block001.half0032Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0032Plan = true :=
  (Bool.and_eq_true_iff.mp half0032_checked).2

private theorem half0033_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0033, GramData.Hexagon.Block001.half0033Geometry, half0033, half0033Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0033_check : check GramData.Hexagon.Block001.half0033 GramData.Hexagon.Block001.half0033Geometry half0033 = true :=
  (Bool.and_eq_true_iff.mp half0033_checked).1
theorem half0033_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0033.rows
    GramData.Hexagon.Block001.half0033Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0033Plan = true :=
  (Bool.and_eq_true_iff.mp half0033_checked).2

private theorem half0034_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0034, GramData.Hexagon.Block001.half0034Geometry, half0034, half0034Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0034_check : check GramData.Hexagon.Block001.half0034 GramData.Hexagon.Block001.half0034Geometry half0034 = true :=
  (Bool.and_eq_true_iff.mp half0034_checked).1
theorem half0034_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0034.rows
    GramData.Hexagon.Block001.half0034Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0034Plan = true :=
  (Bool.and_eq_true_iff.mp half0034_checked).2

private theorem half0035_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0035, GramData.Hexagon.Block001.half0035Geometry, half0035, half0035Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0035_check : check GramData.Hexagon.Block001.half0035 GramData.Hexagon.Block001.half0035Geometry half0035 = true :=
  (Bool.and_eq_true_iff.mp half0035_checked).1
theorem half0035_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0035.rows
    GramData.Hexagon.Block001.half0035Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0035Plan = true :=
  (Bool.and_eq_true_iff.mp half0035_checked).2

private theorem half0036_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0036, GramData.Hexagon.Block001.half0036Geometry, half0036, half0036Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0036_check : check GramData.Hexagon.Block001.half0036 GramData.Hexagon.Block001.half0036Geometry half0036 = true :=
  (Bool.and_eq_true_iff.mp half0036_checked).1
theorem half0036_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0036.rows
    GramData.Hexagon.Block001.half0036Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0036Plan = true :=
  (Bool.and_eq_true_iff.mp half0036_checked).2

private theorem half0037_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block001.half0037, GramData.Hexagon.Block001.half0037Geometry, half0037, half0037Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0037_check : check GramData.Hexagon.Block001.half0037 GramData.Hexagon.Block001.half0037Geometry half0037 = true :=
  (Bool.and_eq_true_iff.mp half0037_checked).1
theorem half0037_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block001.half0037.rows
    GramData.Hexagon.Block001.half0037Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0037Plan = true :=
  (Bool.and_eq_true_iff.mp half0037_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block001
