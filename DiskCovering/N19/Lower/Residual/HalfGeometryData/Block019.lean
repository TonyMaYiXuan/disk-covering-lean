module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block019
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block019
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block019
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0Ry7^TLI5O1$R9ukIVrXJ]sJvhnQfelxI,gb0Kd@ifcXrdtA:Yr+y],+yA*KIh_26jH4=A2z0wtu2LjlR7yxX[1Z2P!nz%v$pdd3*S?ohRR:QFY4~&.s[I6Mz%Ijd[Zwy$AasX^bfC^zDR!9U9-ysc8QzegT0FkqQNBf$_,~d0QrX9el*_ti:I(q![=ZIBCCxFo&V*y*T02zn[vwu=HwQK+$JrEUxBcKyO?j4j+24n$I[WhC&U;7ju0R(E/lyDW3.J;Zntn8U18[nTVlszOoLY~ga&iJ-r5u?6ty0;/~0A@G2&dHLz)vy417(iAI04h2Jix5G[PPleJJUeBNI;XW%hzaNj09GJvL.L~%]nHT7zWp=@2m6~"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0328 : Certificate := decoded.getD 0 defaultCertificate
def half0328Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0329 : Certificate := decoded.getD 1 defaultCertificate
def half0329Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0330 : Certificate := decoded.getD 2 defaultCertificate
def half0330Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0331 : Certificate := decoded.getD 3 defaultCertificate
def half0331Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0332 : Certificate := decoded.getD 4 defaultCertificate
def half0332Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0333 : Certificate := decoded.getD 5 defaultCertificate
def half0333Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0334 : Certificate := decoded.getD 6 defaultCertificate
def half0334Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0335 : Certificate := decoded.getD 7 defaultCertificate
def half0335Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0336 : Certificate := decoded.getD 8 defaultCertificate
def half0336Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0337 : Certificate := decoded.getD 9 defaultCertificate
def half0337Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0338 : Certificate := decoded.getD 10 defaultCertificate
def half0338Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0339 : Certificate := decoded.getD 11 defaultCertificate
def half0339Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0340 : Certificate := decoded.getD 12 defaultCertificate
def half0340Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0341 : Certificate := decoded.getD 13 defaultCertificate
def half0341Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0342 : Certificate := decoded.getD 14 defaultCertificate
def half0342Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0343 : Certificate := decoded.getD 15 defaultCertificate
def half0343Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block019.half0328, GramData.Hexagon.Block019.half0328Geometry, half0328, half0328Plan⟩,
  ⟨GramData.Hexagon.Block019.half0329, GramData.Hexagon.Block019.half0329Geometry, half0329, half0329Plan⟩,
  ⟨GramData.Hexagon.Block019.half0330, GramData.Hexagon.Block019.half0330Geometry, half0330, half0330Plan⟩,
  ⟨GramData.Hexagon.Block019.half0331, GramData.Hexagon.Block019.half0331Geometry, half0331, half0331Plan⟩,
  ⟨GramData.Hexagon.Block019.half0332, GramData.Hexagon.Block019.half0332Geometry, half0332, half0332Plan⟩,
  ⟨GramData.Hexagon.Block019.half0333, GramData.Hexagon.Block019.half0333Geometry, half0333, half0333Plan⟩,
  ⟨GramData.Hexagon.Block019.half0334, GramData.Hexagon.Block019.half0334Geometry, half0334, half0334Plan⟩,
  ⟨GramData.Hexagon.Block019.half0335, GramData.Hexagon.Block019.half0335Geometry, half0335, half0335Plan⟩,
  ⟨GramData.Hexagon.Block019.half0336, GramData.Hexagon.Block019.half0336Geometry, half0336, half0336Plan⟩,
  ⟨GramData.Hexagon.Block019.half0337, GramData.Hexagon.Block019.half0337Geometry, half0337, half0337Plan⟩,
  ⟨GramData.Hexagon.Block019.half0338, GramData.Hexagon.Block019.half0338Geometry, half0338, half0338Plan⟩,
  ⟨GramData.Hexagon.Block019.half0339, GramData.Hexagon.Block019.half0339Geometry, half0339, half0339Plan⟩,
  ⟨GramData.Hexagon.Block019.half0340, GramData.Hexagon.Block019.half0340Geometry, half0340, half0340Plan⟩,
  ⟨GramData.Hexagon.Block019.half0341, GramData.Hexagon.Block019.half0341Geometry, half0341, half0341Plan⟩,
  ⟨GramData.Hexagon.Block019.half0342, GramData.Hexagon.Block019.half0342Geometry, half0342, half0342Plan⟩,
  ⟨GramData.Hexagon.Block019.half0343, GramData.Hexagon.Block019.half0343Geometry, half0343, half0343Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0328_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0328, GramData.Hexagon.Block019.half0328Geometry, half0328, half0328Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0328_check : check GramData.Hexagon.Block019.half0328 GramData.Hexagon.Block019.half0328Geometry half0328 = true :=
  (Bool.and_eq_true_iff.mp half0328_checked).1
theorem half0328_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0328.rows
    GramData.Hexagon.Block019.half0328Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0328Plan = true :=
  (Bool.and_eq_true_iff.mp half0328_checked).2

private theorem half0329_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0329, GramData.Hexagon.Block019.half0329Geometry, half0329, half0329Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0329_check : check GramData.Hexagon.Block019.half0329 GramData.Hexagon.Block019.half0329Geometry half0329 = true :=
  (Bool.and_eq_true_iff.mp half0329_checked).1
theorem half0329_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0329.rows
    GramData.Hexagon.Block019.half0329Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0329Plan = true :=
  (Bool.and_eq_true_iff.mp half0329_checked).2

private theorem half0330_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0330, GramData.Hexagon.Block019.half0330Geometry, half0330, half0330Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0330_check : check GramData.Hexagon.Block019.half0330 GramData.Hexagon.Block019.half0330Geometry half0330 = true :=
  (Bool.and_eq_true_iff.mp half0330_checked).1
theorem half0330_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0330.rows
    GramData.Hexagon.Block019.half0330Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0330Plan = true :=
  (Bool.and_eq_true_iff.mp half0330_checked).2

private theorem half0331_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0331, GramData.Hexagon.Block019.half0331Geometry, half0331, half0331Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0331_check : check GramData.Hexagon.Block019.half0331 GramData.Hexagon.Block019.half0331Geometry half0331 = true :=
  (Bool.and_eq_true_iff.mp half0331_checked).1
theorem half0331_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0331.rows
    GramData.Hexagon.Block019.half0331Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0331Plan = true :=
  (Bool.and_eq_true_iff.mp half0331_checked).2

private theorem half0332_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0332, GramData.Hexagon.Block019.half0332Geometry, half0332, half0332Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0332_check : check GramData.Hexagon.Block019.half0332 GramData.Hexagon.Block019.half0332Geometry half0332 = true :=
  (Bool.and_eq_true_iff.mp half0332_checked).1
theorem half0332_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0332.rows
    GramData.Hexagon.Block019.half0332Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0332Plan = true :=
  (Bool.and_eq_true_iff.mp half0332_checked).2

private theorem half0333_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0333, GramData.Hexagon.Block019.half0333Geometry, half0333, half0333Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0333_check : check GramData.Hexagon.Block019.half0333 GramData.Hexagon.Block019.half0333Geometry half0333 = true :=
  (Bool.and_eq_true_iff.mp half0333_checked).1
theorem half0333_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0333.rows
    GramData.Hexagon.Block019.half0333Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0333Plan = true :=
  (Bool.and_eq_true_iff.mp half0333_checked).2

private theorem half0334_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0334, GramData.Hexagon.Block019.half0334Geometry, half0334, half0334Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0334_check : check GramData.Hexagon.Block019.half0334 GramData.Hexagon.Block019.half0334Geometry half0334 = true :=
  (Bool.and_eq_true_iff.mp half0334_checked).1
theorem half0334_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0334.rows
    GramData.Hexagon.Block019.half0334Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0334Plan = true :=
  (Bool.and_eq_true_iff.mp half0334_checked).2

private theorem half0335_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0335, GramData.Hexagon.Block019.half0335Geometry, half0335, half0335Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0335_check : check GramData.Hexagon.Block019.half0335 GramData.Hexagon.Block019.half0335Geometry half0335 = true :=
  (Bool.and_eq_true_iff.mp half0335_checked).1
theorem half0335_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0335.rows
    GramData.Hexagon.Block019.half0335Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0335Plan = true :=
  (Bool.and_eq_true_iff.mp half0335_checked).2

private theorem half0336_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0336, GramData.Hexagon.Block019.half0336Geometry, half0336, half0336Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0336_check : check GramData.Hexagon.Block019.half0336 GramData.Hexagon.Block019.half0336Geometry half0336 = true :=
  (Bool.and_eq_true_iff.mp half0336_checked).1
theorem half0336_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0336.rows
    GramData.Hexagon.Block019.half0336Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0336Plan = true :=
  (Bool.and_eq_true_iff.mp half0336_checked).2

private theorem half0337_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0337, GramData.Hexagon.Block019.half0337Geometry, half0337, half0337Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0337_check : check GramData.Hexagon.Block019.half0337 GramData.Hexagon.Block019.half0337Geometry half0337 = true :=
  (Bool.and_eq_true_iff.mp half0337_checked).1
theorem half0337_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0337.rows
    GramData.Hexagon.Block019.half0337Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0337Plan = true :=
  (Bool.and_eq_true_iff.mp half0337_checked).2

private theorem half0338_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0338, GramData.Hexagon.Block019.half0338Geometry, half0338, half0338Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0338_check : check GramData.Hexagon.Block019.half0338 GramData.Hexagon.Block019.half0338Geometry half0338 = true :=
  (Bool.and_eq_true_iff.mp half0338_checked).1
theorem half0338_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0338.rows
    GramData.Hexagon.Block019.half0338Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0338Plan = true :=
  (Bool.and_eq_true_iff.mp half0338_checked).2

private theorem half0339_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0339, GramData.Hexagon.Block019.half0339Geometry, half0339, half0339Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0339_check : check GramData.Hexagon.Block019.half0339 GramData.Hexagon.Block019.half0339Geometry half0339 = true :=
  (Bool.and_eq_true_iff.mp half0339_checked).1
theorem half0339_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0339.rows
    GramData.Hexagon.Block019.half0339Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0339Plan = true :=
  (Bool.and_eq_true_iff.mp half0339_checked).2

private theorem half0340_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0340, GramData.Hexagon.Block019.half0340Geometry, half0340, half0340Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0340_check : check GramData.Hexagon.Block019.half0340 GramData.Hexagon.Block019.half0340Geometry half0340 = true :=
  (Bool.and_eq_true_iff.mp half0340_checked).1
theorem half0340_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0340.rows
    GramData.Hexagon.Block019.half0340Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0340Plan = true :=
  (Bool.and_eq_true_iff.mp half0340_checked).2

private theorem half0341_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0341, GramData.Hexagon.Block019.half0341Geometry, half0341, half0341Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0341_check : check GramData.Hexagon.Block019.half0341 GramData.Hexagon.Block019.half0341Geometry half0341 = true :=
  (Bool.and_eq_true_iff.mp half0341_checked).1
theorem half0341_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0341.rows
    GramData.Hexagon.Block019.half0341Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0341Plan = true :=
  (Bool.and_eq_true_iff.mp half0341_checked).2

private theorem half0342_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0342, GramData.Hexagon.Block019.half0342Geometry, half0342, half0342Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0342_check : check GramData.Hexagon.Block019.half0342 GramData.Hexagon.Block019.half0342Geometry half0342 = true :=
  (Bool.and_eq_true_iff.mp half0342_checked).1
theorem half0342_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0342.rows
    GramData.Hexagon.Block019.half0342Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0342Plan = true :=
  (Bool.and_eq_true_iff.mp half0342_checked).2

private theorem half0343_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block019.half0343, GramData.Hexagon.Block019.half0343Geometry, half0343, half0343Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0343_check : check GramData.Hexagon.Block019.half0343 GramData.Hexagon.Block019.half0343Geometry half0343 = true :=
  (Bool.and_eq_true_iff.mp half0343_checked).1
theorem half0343_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block019.half0343.rows
    GramData.Hexagon.Block019.half0343Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0343Plan = true :=
  (Bool.and_eq_true_iff.mp half0343_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block019
