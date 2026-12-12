module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block020
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block020
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block020
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0Ry7^TQUEkVm:)0(yNTJ7XJpBATt~8H:Sl8705A4$Wsgp]rXdU+/x8(9#52E3nucF/lP+I/mc7yymJS86O&^c#nOWH~[.luC06(Zlhl6@Hc1)uvr;~Xi.Rn*He%u+j.kN-!3.XZDfV;0PfzSa?pq+:cvNF&Kr_S2x0+[4GoBEj-D~1TA5QYwbT/lHeA-[DYyT)-;14dop70$;:RDf+1@y*7bN:Tt+a@TY-EUeiHY#lH~4w+HQvFCL^xt2V~=1,O5O$q:HaY0._zy;49Sy]3cP&yzgIiisPLJX2;sr*-[e=wCfdga&=f.rIcK:]v,2D/Ap3Jms8YtQJzsLEEDS/(L$U-[t8A(!pHs2va$?avn-1^R?b/:jN0*fC*nPPG@2=l^KBV1pnu2GD;.2S5cvBXS=r-gX?/KYSbG0ux6"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0344 : Certificate := decoded.getD 0 defaultCertificate
def half0344Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0345 : Certificate := decoded.getD 1 defaultCertificate
def half0345Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0346 : Certificate := decoded.getD 2 defaultCertificate
def half0346Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0347 : Certificate := decoded.getD 3 defaultCertificate
def half0347Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0348 : Certificate := decoded.getD 4 defaultCertificate
def half0348Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0349 : Certificate := decoded.getD 5 defaultCertificate
def half0349Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0350 : Certificate := decoded.getD 6 defaultCertificate
def half0350Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0351 : Certificate := decoded.getD 7 defaultCertificate
def half0351Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0352 : Certificate := decoded.getD 8 defaultCertificate
def half0352Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0353 : Certificate := decoded.getD 9 defaultCertificate
def half0353Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0354 : Certificate := decoded.getD 10 defaultCertificate
def half0354Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0355 : Certificate := decoded.getD 11 defaultCertificate
def half0355Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0356 : Certificate := decoded.getD 12 defaultCertificate
def half0356Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0357 : Certificate := decoded.getD 13 defaultCertificate
def half0357Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0358 : Certificate := decoded.getD 14 defaultCertificate
def half0358Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0359 : Certificate := decoded.getD 15 defaultCertificate
def half0359Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block020.half0344, GramData.Hexagon.Block020.half0344Geometry, half0344, half0344Plan⟩,
  ⟨GramData.Hexagon.Block020.half0345, GramData.Hexagon.Block020.half0345Geometry, half0345, half0345Plan⟩,
  ⟨GramData.Hexagon.Block020.half0346, GramData.Hexagon.Block020.half0346Geometry, half0346, half0346Plan⟩,
  ⟨GramData.Hexagon.Block020.half0347, GramData.Hexagon.Block020.half0347Geometry, half0347, half0347Plan⟩,
  ⟨GramData.Hexagon.Block020.half0348, GramData.Hexagon.Block020.half0348Geometry, half0348, half0348Plan⟩,
  ⟨GramData.Hexagon.Block020.half0349, GramData.Hexagon.Block020.half0349Geometry, half0349, half0349Plan⟩,
  ⟨GramData.Hexagon.Block020.half0350, GramData.Hexagon.Block020.half0350Geometry, half0350, half0350Plan⟩,
  ⟨GramData.Hexagon.Block020.half0351, GramData.Hexagon.Block020.half0351Geometry, half0351, half0351Plan⟩,
  ⟨GramData.Hexagon.Block020.half0352, GramData.Hexagon.Block020.half0352Geometry, half0352, half0352Plan⟩,
  ⟨GramData.Hexagon.Block020.half0353, GramData.Hexagon.Block020.half0353Geometry, half0353, half0353Plan⟩,
  ⟨GramData.Hexagon.Block020.half0354, GramData.Hexagon.Block020.half0354Geometry, half0354, half0354Plan⟩,
  ⟨GramData.Hexagon.Block020.half0355, GramData.Hexagon.Block020.half0355Geometry, half0355, half0355Plan⟩,
  ⟨GramData.Hexagon.Block020.half0356, GramData.Hexagon.Block020.half0356Geometry, half0356, half0356Plan⟩,
  ⟨GramData.Hexagon.Block020.half0357, GramData.Hexagon.Block020.half0357Geometry, half0357, half0357Plan⟩,
  ⟨GramData.Hexagon.Block020.half0358, GramData.Hexagon.Block020.half0358Geometry, half0358, half0358Plan⟩,
  ⟨GramData.Hexagon.Block020.half0359, GramData.Hexagon.Block020.half0359Geometry, half0359, half0359Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0344_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0344, GramData.Hexagon.Block020.half0344Geometry, half0344, half0344Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0344_check : check GramData.Hexagon.Block020.half0344 GramData.Hexagon.Block020.half0344Geometry half0344 = true :=
  (Bool.and_eq_true_iff.mp half0344_checked).1
theorem half0344_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0344.rows
    GramData.Hexagon.Block020.half0344Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0344Plan = true :=
  (Bool.and_eq_true_iff.mp half0344_checked).2

private theorem half0345_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0345, GramData.Hexagon.Block020.half0345Geometry, half0345, half0345Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0345_check : check GramData.Hexagon.Block020.half0345 GramData.Hexagon.Block020.half0345Geometry half0345 = true :=
  (Bool.and_eq_true_iff.mp half0345_checked).1
theorem half0345_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0345.rows
    GramData.Hexagon.Block020.half0345Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0345Plan = true :=
  (Bool.and_eq_true_iff.mp half0345_checked).2

private theorem half0346_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0346, GramData.Hexagon.Block020.half0346Geometry, half0346, half0346Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0346_check : check GramData.Hexagon.Block020.half0346 GramData.Hexagon.Block020.half0346Geometry half0346 = true :=
  (Bool.and_eq_true_iff.mp half0346_checked).1
theorem half0346_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0346.rows
    GramData.Hexagon.Block020.half0346Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0346Plan = true :=
  (Bool.and_eq_true_iff.mp half0346_checked).2

private theorem half0347_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0347, GramData.Hexagon.Block020.half0347Geometry, half0347, half0347Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0347_check : check GramData.Hexagon.Block020.half0347 GramData.Hexagon.Block020.half0347Geometry half0347 = true :=
  (Bool.and_eq_true_iff.mp half0347_checked).1
theorem half0347_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0347.rows
    GramData.Hexagon.Block020.half0347Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0347Plan = true :=
  (Bool.and_eq_true_iff.mp half0347_checked).2

private theorem half0348_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0348, GramData.Hexagon.Block020.half0348Geometry, half0348, half0348Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0348_check : check GramData.Hexagon.Block020.half0348 GramData.Hexagon.Block020.half0348Geometry half0348 = true :=
  (Bool.and_eq_true_iff.mp half0348_checked).1
theorem half0348_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0348.rows
    GramData.Hexagon.Block020.half0348Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0348Plan = true :=
  (Bool.and_eq_true_iff.mp half0348_checked).2

private theorem half0349_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0349, GramData.Hexagon.Block020.half0349Geometry, half0349, half0349Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0349_check : check GramData.Hexagon.Block020.half0349 GramData.Hexagon.Block020.half0349Geometry half0349 = true :=
  (Bool.and_eq_true_iff.mp half0349_checked).1
theorem half0349_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0349.rows
    GramData.Hexagon.Block020.half0349Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0349Plan = true :=
  (Bool.and_eq_true_iff.mp half0349_checked).2

private theorem half0350_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0350, GramData.Hexagon.Block020.half0350Geometry, half0350, half0350Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0350_check : check GramData.Hexagon.Block020.half0350 GramData.Hexagon.Block020.half0350Geometry half0350 = true :=
  (Bool.and_eq_true_iff.mp half0350_checked).1
theorem half0350_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0350.rows
    GramData.Hexagon.Block020.half0350Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0350Plan = true :=
  (Bool.and_eq_true_iff.mp half0350_checked).2

private theorem half0351_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0351, GramData.Hexagon.Block020.half0351Geometry, half0351, half0351Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0351_check : check GramData.Hexagon.Block020.half0351 GramData.Hexagon.Block020.half0351Geometry half0351 = true :=
  (Bool.and_eq_true_iff.mp half0351_checked).1
theorem half0351_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0351.rows
    GramData.Hexagon.Block020.half0351Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0351Plan = true :=
  (Bool.and_eq_true_iff.mp half0351_checked).2

private theorem half0352_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0352, GramData.Hexagon.Block020.half0352Geometry, half0352, half0352Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0352_check : check GramData.Hexagon.Block020.half0352 GramData.Hexagon.Block020.half0352Geometry half0352 = true :=
  (Bool.and_eq_true_iff.mp half0352_checked).1
theorem half0352_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0352.rows
    GramData.Hexagon.Block020.half0352Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0352Plan = true :=
  (Bool.and_eq_true_iff.mp half0352_checked).2

private theorem half0353_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0353, GramData.Hexagon.Block020.half0353Geometry, half0353, half0353Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0353_check : check GramData.Hexagon.Block020.half0353 GramData.Hexagon.Block020.half0353Geometry half0353 = true :=
  (Bool.and_eq_true_iff.mp half0353_checked).1
theorem half0353_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0353.rows
    GramData.Hexagon.Block020.half0353Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0353Plan = true :=
  (Bool.and_eq_true_iff.mp half0353_checked).2

private theorem half0354_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0354, GramData.Hexagon.Block020.half0354Geometry, half0354, half0354Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0354_check : check GramData.Hexagon.Block020.half0354 GramData.Hexagon.Block020.half0354Geometry half0354 = true :=
  (Bool.and_eq_true_iff.mp half0354_checked).1
theorem half0354_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0354.rows
    GramData.Hexagon.Block020.half0354Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0354Plan = true :=
  (Bool.and_eq_true_iff.mp half0354_checked).2

private theorem half0355_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0355, GramData.Hexagon.Block020.half0355Geometry, half0355, half0355Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0355_check : check GramData.Hexagon.Block020.half0355 GramData.Hexagon.Block020.half0355Geometry half0355 = true :=
  (Bool.and_eq_true_iff.mp half0355_checked).1
theorem half0355_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0355.rows
    GramData.Hexagon.Block020.half0355Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0355Plan = true :=
  (Bool.and_eq_true_iff.mp half0355_checked).2

private theorem half0356_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0356, GramData.Hexagon.Block020.half0356Geometry, half0356, half0356Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0356_check : check GramData.Hexagon.Block020.half0356 GramData.Hexagon.Block020.half0356Geometry half0356 = true :=
  (Bool.and_eq_true_iff.mp half0356_checked).1
theorem half0356_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0356.rows
    GramData.Hexagon.Block020.half0356Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0356Plan = true :=
  (Bool.and_eq_true_iff.mp half0356_checked).2

private theorem half0357_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0357, GramData.Hexagon.Block020.half0357Geometry, half0357, half0357Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0357_check : check GramData.Hexagon.Block020.half0357 GramData.Hexagon.Block020.half0357Geometry half0357 = true :=
  (Bool.and_eq_true_iff.mp half0357_checked).1
theorem half0357_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0357.rows
    GramData.Hexagon.Block020.half0357Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0357Plan = true :=
  (Bool.and_eq_true_iff.mp half0357_checked).2

private theorem half0358_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0358, GramData.Hexagon.Block020.half0358Geometry, half0358, half0358Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0358_check : check GramData.Hexagon.Block020.half0358 GramData.Hexagon.Block020.half0358Geometry half0358 = true :=
  (Bool.and_eq_true_iff.mp half0358_checked).1
theorem half0358_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0358.rows
    GramData.Hexagon.Block020.half0358Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0358Plan = true :=
  (Bool.and_eq_true_iff.mp half0358_checked).2

private theorem half0359_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block020.half0359, GramData.Hexagon.Block020.half0359Geometry, half0359, half0359Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0359_check : check GramData.Hexagon.Block020.half0359 GramData.Hexagon.Block020.half0359Geometry half0359 = true :=
  (Bool.and_eq_true_iff.mp half0359_checked).1
theorem half0359_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block020.half0359.rows
    GramData.Hexagon.Block020.half0359Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0359Plan = true :=
  (Bool.and_eq_true_iff.mp half0359_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block020
