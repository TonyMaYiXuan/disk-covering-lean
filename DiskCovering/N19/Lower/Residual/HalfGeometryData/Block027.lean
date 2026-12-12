module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block027
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block027
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block027
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UB/2S2iCWLI5-0Fh4K]a(UKkLLvmYLCH*?keXda05ZzWpD;?I+QDGz,kJ4vyN)a+pk;0-GVSuWYuzDP!N9h-E)Wqi^FW_W1,SqV6(K;*fT$f1tN!xX?uR@_fGT~g:R.sZ7xQUz&/5[P*:yQH[,aG2^7%(LthGKB&=eLZ-8u4r[S1Y90-cr~5ETQW3Z8)kgb,o;4,Swbhi(xwD]qkjfSiDX1wsbUASwqyjyxE4Z3A(ZU.#jDaBvV~qiu6626y+&fC[BLR7eOjItVfVxAg[bJJ0;W1w;:=Bm?12Y@k9/3zqF=QobZnL_Ake!PiEg:YyVI!%7UZsell);%6;.0^8U5"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0456 : Certificate := decoded.getD 0 defaultCertificate
def half0456Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0457 : Certificate := decoded.getD 1 defaultCertificate
def half0457Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0458 : Certificate := decoded.getD 2 defaultCertificate
def half0458Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0459 : Certificate := decoded.getD 3 defaultCertificate
def half0459Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0460 : Certificate := decoded.getD 4 defaultCertificate
def half0460Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0461 : Certificate := decoded.getD 5 defaultCertificate
def half0461Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0462 : Certificate := decoded.getD 6 defaultCertificate
def half0462Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0463 : Certificate := decoded.getD 7 defaultCertificate
def half0463Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0464 : Certificate := decoded.getD 8 defaultCertificate
def half0464Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0465 : Certificate := decoded.getD 9 defaultCertificate
def half0465Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0466 : Certificate := decoded.getD 10 defaultCertificate
def half0466Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0467 : Certificate := decoded.getD 11 defaultCertificate
def half0467Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0468 : Certificate := decoded.getD 12 defaultCertificate
def half0468Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0469 : Certificate := decoded.getD 13 defaultCertificate
def half0469Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0470 : Certificate := decoded.getD 14 defaultCertificate
def half0470Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0471 : Certificate := decoded.getD 15 defaultCertificate
def half0471Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block027.half0456, GramData.Hexagon.Block027.half0456Geometry, half0456, half0456Plan⟩,
  ⟨GramData.Hexagon.Block027.half0457, GramData.Hexagon.Block027.half0457Geometry, half0457, half0457Plan⟩,
  ⟨GramData.Hexagon.Block027.half0458, GramData.Hexagon.Block027.half0458Geometry, half0458, half0458Plan⟩,
  ⟨GramData.Hexagon.Block027.half0459, GramData.Hexagon.Block027.half0459Geometry, half0459, half0459Plan⟩,
  ⟨GramData.Hexagon.Block027.half0460, GramData.Hexagon.Block027.half0460Geometry, half0460, half0460Plan⟩,
  ⟨GramData.Hexagon.Block027.half0461, GramData.Hexagon.Block027.half0461Geometry, half0461, half0461Plan⟩,
  ⟨GramData.Hexagon.Block027.half0462, GramData.Hexagon.Block027.half0462Geometry, half0462, half0462Plan⟩,
  ⟨GramData.Hexagon.Block027.half0463, GramData.Hexagon.Block027.half0463Geometry, half0463, half0463Plan⟩,
  ⟨GramData.Hexagon.Block027.half0464, GramData.Hexagon.Block027.half0464Geometry, half0464, half0464Plan⟩,
  ⟨GramData.Hexagon.Block027.half0465, GramData.Hexagon.Block027.half0465Geometry, half0465, half0465Plan⟩,
  ⟨GramData.Hexagon.Block027.half0466, GramData.Hexagon.Block027.half0466Geometry, half0466, half0466Plan⟩,
  ⟨GramData.Hexagon.Block027.half0467, GramData.Hexagon.Block027.half0467Geometry, half0467, half0467Plan⟩,
  ⟨GramData.Hexagon.Block027.half0468, GramData.Hexagon.Block027.half0468Geometry, half0468, half0468Plan⟩,
  ⟨GramData.Hexagon.Block027.half0469, GramData.Hexagon.Block027.half0469Geometry, half0469, half0469Plan⟩,
  ⟨GramData.Hexagon.Block027.half0470, GramData.Hexagon.Block027.half0470Geometry, half0470, half0470Plan⟩,
  ⟨GramData.Hexagon.Block027.half0471, GramData.Hexagon.Block027.half0471Geometry, half0471, half0471Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0456_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0456, GramData.Hexagon.Block027.half0456Geometry, half0456, half0456Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0456_check : check GramData.Hexagon.Block027.half0456 GramData.Hexagon.Block027.half0456Geometry half0456 = true :=
  (Bool.and_eq_true_iff.mp half0456_checked).1
theorem half0456_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0456.rows
    GramData.Hexagon.Block027.half0456Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0456Plan = true :=
  (Bool.and_eq_true_iff.mp half0456_checked).2

private theorem half0457_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0457, GramData.Hexagon.Block027.half0457Geometry, half0457, half0457Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0457_check : check GramData.Hexagon.Block027.half0457 GramData.Hexagon.Block027.half0457Geometry half0457 = true :=
  (Bool.and_eq_true_iff.mp half0457_checked).1
theorem half0457_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0457.rows
    GramData.Hexagon.Block027.half0457Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0457Plan = true :=
  (Bool.and_eq_true_iff.mp half0457_checked).2

private theorem half0458_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0458, GramData.Hexagon.Block027.half0458Geometry, half0458, half0458Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0458_check : check GramData.Hexagon.Block027.half0458 GramData.Hexagon.Block027.half0458Geometry half0458 = true :=
  (Bool.and_eq_true_iff.mp half0458_checked).1
theorem half0458_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0458.rows
    GramData.Hexagon.Block027.half0458Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0458Plan = true :=
  (Bool.and_eq_true_iff.mp half0458_checked).2

private theorem half0459_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0459, GramData.Hexagon.Block027.half0459Geometry, half0459, half0459Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0459_check : check GramData.Hexagon.Block027.half0459 GramData.Hexagon.Block027.half0459Geometry half0459 = true :=
  (Bool.and_eq_true_iff.mp half0459_checked).1
theorem half0459_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0459.rows
    GramData.Hexagon.Block027.half0459Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0459Plan = true :=
  (Bool.and_eq_true_iff.mp half0459_checked).2

private theorem half0460_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0460, GramData.Hexagon.Block027.half0460Geometry, half0460, half0460Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0460_check : check GramData.Hexagon.Block027.half0460 GramData.Hexagon.Block027.half0460Geometry half0460 = true :=
  (Bool.and_eq_true_iff.mp half0460_checked).1
theorem half0460_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0460.rows
    GramData.Hexagon.Block027.half0460Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0460Plan = true :=
  (Bool.and_eq_true_iff.mp half0460_checked).2

private theorem half0461_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0461, GramData.Hexagon.Block027.half0461Geometry, half0461, half0461Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0461_check : check GramData.Hexagon.Block027.half0461 GramData.Hexagon.Block027.half0461Geometry half0461 = true :=
  (Bool.and_eq_true_iff.mp half0461_checked).1
theorem half0461_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0461.rows
    GramData.Hexagon.Block027.half0461Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0461Plan = true :=
  (Bool.and_eq_true_iff.mp half0461_checked).2

private theorem half0462_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0462, GramData.Hexagon.Block027.half0462Geometry, half0462, half0462Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0462_check : check GramData.Hexagon.Block027.half0462 GramData.Hexagon.Block027.half0462Geometry half0462 = true :=
  (Bool.and_eq_true_iff.mp half0462_checked).1
theorem half0462_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0462.rows
    GramData.Hexagon.Block027.half0462Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0462Plan = true :=
  (Bool.and_eq_true_iff.mp half0462_checked).2

private theorem half0463_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0463, GramData.Hexagon.Block027.half0463Geometry, half0463, half0463Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0463_check : check GramData.Hexagon.Block027.half0463 GramData.Hexagon.Block027.half0463Geometry half0463 = true :=
  (Bool.and_eq_true_iff.mp half0463_checked).1
theorem half0463_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0463.rows
    GramData.Hexagon.Block027.half0463Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0463Plan = true :=
  (Bool.and_eq_true_iff.mp half0463_checked).2

private theorem half0464_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0464, GramData.Hexagon.Block027.half0464Geometry, half0464, half0464Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0464_check : check GramData.Hexagon.Block027.half0464 GramData.Hexagon.Block027.half0464Geometry half0464 = true :=
  (Bool.and_eq_true_iff.mp half0464_checked).1
theorem half0464_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0464.rows
    GramData.Hexagon.Block027.half0464Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0464Plan = true :=
  (Bool.and_eq_true_iff.mp half0464_checked).2

private theorem half0465_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0465, GramData.Hexagon.Block027.half0465Geometry, half0465, half0465Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0465_check : check GramData.Hexagon.Block027.half0465 GramData.Hexagon.Block027.half0465Geometry half0465 = true :=
  (Bool.and_eq_true_iff.mp half0465_checked).1
theorem half0465_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0465.rows
    GramData.Hexagon.Block027.half0465Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0465Plan = true :=
  (Bool.and_eq_true_iff.mp half0465_checked).2

private theorem half0466_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0466, GramData.Hexagon.Block027.half0466Geometry, half0466, half0466Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0466_check : check GramData.Hexagon.Block027.half0466 GramData.Hexagon.Block027.half0466Geometry half0466 = true :=
  (Bool.and_eq_true_iff.mp half0466_checked).1
theorem half0466_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0466.rows
    GramData.Hexagon.Block027.half0466Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0466Plan = true :=
  (Bool.and_eq_true_iff.mp half0466_checked).2

private theorem half0467_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0467, GramData.Hexagon.Block027.half0467Geometry, half0467, half0467Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0467_check : check GramData.Hexagon.Block027.half0467 GramData.Hexagon.Block027.half0467Geometry half0467 = true :=
  (Bool.and_eq_true_iff.mp half0467_checked).1
theorem half0467_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0467.rows
    GramData.Hexagon.Block027.half0467Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0467Plan = true :=
  (Bool.and_eq_true_iff.mp half0467_checked).2

private theorem half0468_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0468, GramData.Hexagon.Block027.half0468Geometry, half0468, half0468Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0468_check : check GramData.Hexagon.Block027.half0468 GramData.Hexagon.Block027.half0468Geometry half0468 = true :=
  (Bool.and_eq_true_iff.mp half0468_checked).1
theorem half0468_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0468.rows
    GramData.Hexagon.Block027.half0468Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0468Plan = true :=
  (Bool.and_eq_true_iff.mp half0468_checked).2

private theorem half0469_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0469, GramData.Hexagon.Block027.half0469Geometry, half0469, half0469Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0469_check : check GramData.Hexagon.Block027.half0469 GramData.Hexagon.Block027.half0469Geometry half0469 = true :=
  (Bool.and_eq_true_iff.mp half0469_checked).1
theorem half0469_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0469.rows
    GramData.Hexagon.Block027.half0469Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0469Plan = true :=
  (Bool.and_eq_true_iff.mp half0469_checked).2

private theorem half0470_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0470, GramData.Hexagon.Block027.half0470Geometry, half0470, half0470Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0470_check : check GramData.Hexagon.Block027.half0470 GramData.Hexagon.Block027.half0470Geometry half0470 = true :=
  (Bool.and_eq_true_iff.mp half0470_checked).1
theorem half0470_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0470.rows
    GramData.Hexagon.Block027.half0470Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0470Plan = true :=
  (Bool.and_eq_true_iff.mp half0470_checked).2

private theorem half0471_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block027.half0471, GramData.Hexagon.Block027.half0471Geometry, half0471, half0471Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0471_check : check GramData.Hexagon.Block027.half0471 GramData.Hexagon.Block027.half0471Geometry half0471 = true :=
  (Bool.and_eq_true_iff.mp half0471_checked).1
theorem half0471_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block027.half0471.rows
    GramData.Hexagon.Block027.half0471Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0471Plan = true :=
  (Bool.and_eq_true_iff.mp half0471_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block027
