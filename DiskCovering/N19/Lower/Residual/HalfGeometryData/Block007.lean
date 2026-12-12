module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block007
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block007
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block007
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15XEh%lLI5*FFh4K]Zq^m&=gj)n:yIW;41Fy^3-$v3l[1]_+!%IG:wO+IGorf;lrR:;6vOx7bcJNgfo,L)02*b3WiSO!ER=:)]sJvcV@?YP0h.q45RwmoLIxeOLf.$p18]ZQGNFaoa4Ba1fjEE~)xZNF6+hr2fT$f1^0uf1MplMW%nHkUoTvb)Wm_nTqcw1Z7.9oD;%+N]x^MLS$.8hDt%J4UF/H.)0j6oZG6)lhtAsKDq5[EE*$=:2%A#3)Q7pdb6*@_y:.~nN,,VQFtxN.HQ7]lrtPn:5!Ijh.txN.HQ7]lr01L;hD24$c02yBr7uRtZ,Nvx(/PmR7Am-THW)KR5p#gY86$79G0ffvD"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0124 : Certificate := decoded.getD 0 defaultCertificate
def half0124Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0125 : Certificate := decoded.getD 1 defaultCertificate
def half0125Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0126 : Certificate := decoded.getD 2 defaultCertificate
def half0126Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0127 : Certificate := decoded.getD 3 defaultCertificate
def half0127Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0128 : Certificate := decoded.getD 4 defaultCertificate
def half0128Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0129 : Certificate := decoded.getD 5 defaultCertificate
def half0129Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0130 : Certificate := decoded.getD 6 defaultCertificate
def half0130Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0131 : Certificate := decoded.getD 7 defaultCertificate
def half0131Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0132 : Certificate := decoded.getD 8 defaultCertificate
def half0132Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0133 : Certificate := decoded.getD 9 defaultCertificate
def half0133Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0134 : Certificate := decoded.getD 10 defaultCertificate
def half0134Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0135 : Certificate := decoded.getD 11 defaultCertificate
def half0135Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0136 : Certificate := decoded.getD 12 defaultCertificate
def half0136Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0137 : Certificate := decoded.getD 13 defaultCertificate
def half0137Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0138 : Certificate := decoded.getD 14 defaultCertificate
def half0138Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0139 : Certificate := decoded.getD 15 defaultCertificate
def half0139Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block007.half0124, GramData.Hexagon.Block007.half0124Geometry, half0124, half0124Plan⟩,
  ⟨GramData.Hexagon.Block007.half0125, GramData.Hexagon.Block007.half0125Geometry, half0125, half0125Plan⟩,
  ⟨GramData.Hexagon.Block007.half0126, GramData.Hexagon.Block007.half0126Geometry, half0126, half0126Plan⟩,
  ⟨GramData.Hexagon.Block007.half0127, GramData.Hexagon.Block007.half0127Geometry, half0127, half0127Plan⟩,
  ⟨GramData.Hexagon.Block007.half0128, GramData.Hexagon.Block007.half0128Geometry, half0128, half0128Plan⟩,
  ⟨GramData.Hexagon.Block007.half0129, GramData.Hexagon.Block007.half0129Geometry, half0129, half0129Plan⟩,
  ⟨GramData.Hexagon.Block007.half0130, GramData.Hexagon.Block007.half0130Geometry, half0130, half0130Plan⟩,
  ⟨GramData.Hexagon.Block007.half0131, GramData.Hexagon.Block007.half0131Geometry, half0131, half0131Plan⟩,
  ⟨GramData.Hexagon.Block007.half0132, GramData.Hexagon.Block007.half0132Geometry, half0132, half0132Plan⟩,
  ⟨GramData.Hexagon.Block007.half0133, GramData.Hexagon.Block007.half0133Geometry, half0133, half0133Plan⟩,
  ⟨GramData.Hexagon.Block007.half0134, GramData.Hexagon.Block007.half0134Geometry, half0134, half0134Plan⟩,
  ⟨GramData.Hexagon.Block007.half0135, GramData.Hexagon.Block007.half0135Geometry, half0135, half0135Plan⟩,
  ⟨GramData.Hexagon.Block007.half0136, GramData.Hexagon.Block007.half0136Geometry, half0136, half0136Plan⟩,
  ⟨GramData.Hexagon.Block007.half0137, GramData.Hexagon.Block007.half0137Geometry, half0137, half0137Plan⟩,
  ⟨GramData.Hexagon.Block007.half0138, GramData.Hexagon.Block007.half0138Geometry, half0138, half0138Plan⟩,
  ⟨GramData.Hexagon.Block007.half0139, GramData.Hexagon.Block007.half0139Geometry, half0139, half0139Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0124_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0124, GramData.Hexagon.Block007.half0124Geometry, half0124, half0124Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0124_check : check GramData.Hexagon.Block007.half0124 GramData.Hexagon.Block007.half0124Geometry half0124 = true :=
  (Bool.and_eq_true_iff.mp half0124_checked).1
theorem half0124_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0124.rows
    GramData.Hexagon.Block007.half0124Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0124Plan = true :=
  (Bool.and_eq_true_iff.mp half0124_checked).2

private theorem half0125_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0125, GramData.Hexagon.Block007.half0125Geometry, half0125, half0125Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0125_check : check GramData.Hexagon.Block007.half0125 GramData.Hexagon.Block007.half0125Geometry half0125 = true :=
  (Bool.and_eq_true_iff.mp half0125_checked).1
theorem half0125_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0125.rows
    GramData.Hexagon.Block007.half0125Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0125Plan = true :=
  (Bool.and_eq_true_iff.mp half0125_checked).2

private theorem half0126_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0126, GramData.Hexagon.Block007.half0126Geometry, half0126, half0126Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0126_check : check GramData.Hexagon.Block007.half0126 GramData.Hexagon.Block007.half0126Geometry half0126 = true :=
  (Bool.and_eq_true_iff.mp half0126_checked).1
theorem half0126_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0126.rows
    GramData.Hexagon.Block007.half0126Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0126Plan = true :=
  (Bool.and_eq_true_iff.mp half0126_checked).2

private theorem half0127_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0127, GramData.Hexagon.Block007.half0127Geometry, half0127, half0127Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0127_check : check GramData.Hexagon.Block007.half0127 GramData.Hexagon.Block007.half0127Geometry half0127 = true :=
  (Bool.and_eq_true_iff.mp half0127_checked).1
theorem half0127_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0127.rows
    GramData.Hexagon.Block007.half0127Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0127Plan = true :=
  (Bool.and_eq_true_iff.mp half0127_checked).2

private theorem half0128_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0128, GramData.Hexagon.Block007.half0128Geometry, half0128, half0128Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0128_check : check GramData.Hexagon.Block007.half0128 GramData.Hexagon.Block007.half0128Geometry half0128 = true :=
  (Bool.and_eq_true_iff.mp half0128_checked).1
theorem half0128_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0128.rows
    GramData.Hexagon.Block007.half0128Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0128Plan = true :=
  (Bool.and_eq_true_iff.mp half0128_checked).2

private theorem half0129_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0129, GramData.Hexagon.Block007.half0129Geometry, half0129, half0129Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0129_check : check GramData.Hexagon.Block007.half0129 GramData.Hexagon.Block007.half0129Geometry half0129 = true :=
  (Bool.and_eq_true_iff.mp half0129_checked).1
theorem half0129_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0129.rows
    GramData.Hexagon.Block007.half0129Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0129Plan = true :=
  (Bool.and_eq_true_iff.mp half0129_checked).2

private theorem half0130_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0130, GramData.Hexagon.Block007.half0130Geometry, half0130, half0130Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0130_check : check GramData.Hexagon.Block007.half0130 GramData.Hexagon.Block007.half0130Geometry half0130 = true :=
  (Bool.and_eq_true_iff.mp half0130_checked).1
theorem half0130_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0130.rows
    GramData.Hexagon.Block007.half0130Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0130Plan = true :=
  (Bool.and_eq_true_iff.mp half0130_checked).2

private theorem half0131_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0131, GramData.Hexagon.Block007.half0131Geometry, half0131, half0131Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0131_check : check GramData.Hexagon.Block007.half0131 GramData.Hexagon.Block007.half0131Geometry half0131 = true :=
  (Bool.and_eq_true_iff.mp half0131_checked).1
theorem half0131_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0131.rows
    GramData.Hexagon.Block007.half0131Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0131Plan = true :=
  (Bool.and_eq_true_iff.mp half0131_checked).2

private theorem half0132_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0132, GramData.Hexagon.Block007.half0132Geometry, half0132, half0132Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0132_check : check GramData.Hexagon.Block007.half0132 GramData.Hexagon.Block007.half0132Geometry half0132 = true :=
  (Bool.and_eq_true_iff.mp half0132_checked).1
theorem half0132_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0132.rows
    GramData.Hexagon.Block007.half0132Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0132Plan = true :=
  (Bool.and_eq_true_iff.mp half0132_checked).2

private theorem half0133_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0133, GramData.Hexagon.Block007.half0133Geometry, half0133, half0133Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0133_check : check GramData.Hexagon.Block007.half0133 GramData.Hexagon.Block007.half0133Geometry half0133 = true :=
  (Bool.and_eq_true_iff.mp half0133_checked).1
theorem half0133_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0133.rows
    GramData.Hexagon.Block007.half0133Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0133Plan = true :=
  (Bool.and_eq_true_iff.mp half0133_checked).2

private theorem half0134_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0134, GramData.Hexagon.Block007.half0134Geometry, half0134, half0134Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0134_check : check GramData.Hexagon.Block007.half0134 GramData.Hexagon.Block007.half0134Geometry half0134 = true :=
  (Bool.and_eq_true_iff.mp half0134_checked).1
theorem half0134_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0134.rows
    GramData.Hexagon.Block007.half0134Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0134Plan = true :=
  (Bool.and_eq_true_iff.mp half0134_checked).2

private theorem half0135_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0135, GramData.Hexagon.Block007.half0135Geometry, half0135, half0135Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0135_check : check GramData.Hexagon.Block007.half0135 GramData.Hexagon.Block007.half0135Geometry half0135 = true :=
  (Bool.and_eq_true_iff.mp half0135_checked).1
theorem half0135_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0135.rows
    GramData.Hexagon.Block007.half0135Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0135Plan = true :=
  (Bool.and_eq_true_iff.mp half0135_checked).2

private theorem half0136_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0136, GramData.Hexagon.Block007.half0136Geometry, half0136, half0136Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0136_check : check GramData.Hexagon.Block007.half0136 GramData.Hexagon.Block007.half0136Geometry half0136 = true :=
  (Bool.and_eq_true_iff.mp half0136_checked).1
theorem half0136_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0136.rows
    GramData.Hexagon.Block007.half0136Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0136Plan = true :=
  (Bool.and_eq_true_iff.mp half0136_checked).2

private theorem half0137_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0137, GramData.Hexagon.Block007.half0137Geometry, half0137, half0137Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0137_check : check GramData.Hexagon.Block007.half0137 GramData.Hexagon.Block007.half0137Geometry half0137 = true :=
  (Bool.and_eq_true_iff.mp half0137_checked).1
theorem half0137_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0137.rows
    GramData.Hexagon.Block007.half0137Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0137Plan = true :=
  (Bool.and_eq_true_iff.mp half0137_checked).2

private theorem half0138_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0138, GramData.Hexagon.Block007.half0138Geometry, half0138, half0138Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0138_check : check GramData.Hexagon.Block007.half0138 GramData.Hexagon.Block007.half0138Geometry half0138 = true :=
  (Bool.and_eq_true_iff.mp half0138_checked).1
theorem half0138_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0138.rows
    GramData.Hexagon.Block007.half0138Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0138Plan = true :=
  (Bool.and_eq_true_iff.mp half0138_checked).2

private theorem half0139_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block007.half0139, GramData.Hexagon.Block007.half0139Geometry, half0139, half0139Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0139_check : check GramData.Hexagon.Block007.half0139 GramData.Hexagon.Block007.half0139Geometry half0139 = true :=
  (Bool.and_eq_true_iff.mp half0139_checked).1
theorem half0139_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block007.half0139.rows
    GramData.Hexagon.Block007.half0139Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0139Plan = true :=
  (Bool.and_eq_true_iff.mp half0139_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block007
