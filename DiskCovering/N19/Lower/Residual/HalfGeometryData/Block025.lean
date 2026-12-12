module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block025
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block025
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block025
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0^El!92*!0S7RR;LI5-0Fh4K]@cfFOvSaFx((PPFD:wBsxD[BmskRQoinZClSr)4mpq.g)vNF&KnRHg2weFCtuy8GmQ,B7H]+Ubx?~.m*^At;,nP~tC0A,u]q!1zC0M]6HA&Cykn2T2=Of~u?0aRrxz*Oz820]XGFWY]/Iv?=TqLBem43cX(]8#)!N;8C=a@TY-EUeiH9vv[6hkFJr:]G2lc2(LC-XTNiPWn.j.j^l7ClnRVYye~crIni=6$7FI8IidV=$kt_1y8-WXb3T^H:LD4p79w)0,[[c5&]h1f((Ea?kIbByS+vYsE[n6fP**yK@CT0jKT~cI%P*KW6tWB?tQxJV32o)18Bg43WNn/KvWKZ0suo"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0424 : Certificate := decoded.getD 0 defaultCertificate
def half0424Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0425 : Certificate := decoded.getD 1 defaultCertificate
def half0425Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0426 : Certificate := decoded.getD 2 defaultCertificate
def half0426Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0427 : Certificate := decoded.getD 3 defaultCertificate
def half0427Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0428 : Certificate := decoded.getD 4 defaultCertificate
def half0428Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0429 : Certificate := decoded.getD 5 defaultCertificate
def half0429Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0430 : Certificate := decoded.getD 6 defaultCertificate
def half0430Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0431 : Certificate := decoded.getD 7 defaultCertificate
def half0431Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0432 : Certificate := decoded.getD 8 defaultCertificate
def half0432Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0433 : Certificate := decoded.getD 9 defaultCertificate
def half0433Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0434 : Certificate := decoded.getD 10 defaultCertificate
def half0434Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0435 : Certificate := decoded.getD 11 defaultCertificate
def half0435Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0436 : Certificate := decoded.getD 12 defaultCertificate
def half0436Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0437 : Certificate := decoded.getD 13 defaultCertificate
def half0437Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0438 : Certificate := decoded.getD 14 defaultCertificate
def half0438Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0439 : Certificate := decoded.getD 15 defaultCertificate
def half0439Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block025.half0424, GramData.Hexagon.Block025.half0424Geometry, half0424, half0424Plan⟩,
  ⟨GramData.Hexagon.Block025.half0425, GramData.Hexagon.Block025.half0425Geometry, half0425, half0425Plan⟩,
  ⟨GramData.Hexagon.Block025.half0426, GramData.Hexagon.Block025.half0426Geometry, half0426, half0426Plan⟩,
  ⟨GramData.Hexagon.Block025.half0427, GramData.Hexagon.Block025.half0427Geometry, half0427, half0427Plan⟩,
  ⟨GramData.Hexagon.Block025.half0428, GramData.Hexagon.Block025.half0428Geometry, half0428, half0428Plan⟩,
  ⟨GramData.Hexagon.Block025.half0429, GramData.Hexagon.Block025.half0429Geometry, half0429, half0429Plan⟩,
  ⟨GramData.Hexagon.Block025.half0430, GramData.Hexagon.Block025.half0430Geometry, half0430, half0430Plan⟩,
  ⟨GramData.Hexagon.Block025.half0431, GramData.Hexagon.Block025.half0431Geometry, half0431, half0431Plan⟩,
  ⟨GramData.Hexagon.Block025.half0432, GramData.Hexagon.Block025.half0432Geometry, half0432, half0432Plan⟩,
  ⟨GramData.Hexagon.Block025.half0433, GramData.Hexagon.Block025.half0433Geometry, half0433, half0433Plan⟩,
  ⟨GramData.Hexagon.Block025.half0434, GramData.Hexagon.Block025.half0434Geometry, half0434, half0434Plan⟩,
  ⟨GramData.Hexagon.Block025.half0435, GramData.Hexagon.Block025.half0435Geometry, half0435, half0435Plan⟩,
  ⟨GramData.Hexagon.Block025.half0436, GramData.Hexagon.Block025.half0436Geometry, half0436, half0436Plan⟩,
  ⟨GramData.Hexagon.Block025.half0437, GramData.Hexagon.Block025.half0437Geometry, half0437, half0437Plan⟩,
  ⟨GramData.Hexagon.Block025.half0438, GramData.Hexagon.Block025.half0438Geometry, half0438, half0438Plan⟩,
  ⟨GramData.Hexagon.Block025.half0439, GramData.Hexagon.Block025.half0439Geometry, half0439, half0439Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0424_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0424, GramData.Hexagon.Block025.half0424Geometry, half0424, half0424Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0424_check : check GramData.Hexagon.Block025.half0424 GramData.Hexagon.Block025.half0424Geometry half0424 = true :=
  (Bool.and_eq_true_iff.mp half0424_checked).1
theorem half0424_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0424.rows
    GramData.Hexagon.Block025.half0424Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0424Plan = true :=
  (Bool.and_eq_true_iff.mp half0424_checked).2

private theorem half0425_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0425, GramData.Hexagon.Block025.half0425Geometry, half0425, half0425Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0425_check : check GramData.Hexagon.Block025.half0425 GramData.Hexagon.Block025.half0425Geometry half0425 = true :=
  (Bool.and_eq_true_iff.mp half0425_checked).1
theorem half0425_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0425.rows
    GramData.Hexagon.Block025.half0425Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0425Plan = true :=
  (Bool.and_eq_true_iff.mp half0425_checked).2

private theorem half0426_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0426, GramData.Hexagon.Block025.half0426Geometry, half0426, half0426Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0426_check : check GramData.Hexagon.Block025.half0426 GramData.Hexagon.Block025.half0426Geometry half0426 = true :=
  (Bool.and_eq_true_iff.mp half0426_checked).1
theorem half0426_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0426.rows
    GramData.Hexagon.Block025.half0426Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0426Plan = true :=
  (Bool.and_eq_true_iff.mp half0426_checked).2

private theorem half0427_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0427, GramData.Hexagon.Block025.half0427Geometry, half0427, half0427Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0427_check : check GramData.Hexagon.Block025.half0427 GramData.Hexagon.Block025.half0427Geometry half0427 = true :=
  (Bool.and_eq_true_iff.mp half0427_checked).1
theorem half0427_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0427.rows
    GramData.Hexagon.Block025.half0427Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0427Plan = true :=
  (Bool.and_eq_true_iff.mp half0427_checked).2

private theorem half0428_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0428, GramData.Hexagon.Block025.half0428Geometry, half0428, half0428Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0428_check : check GramData.Hexagon.Block025.half0428 GramData.Hexagon.Block025.half0428Geometry half0428 = true :=
  (Bool.and_eq_true_iff.mp half0428_checked).1
theorem half0428_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0428.rows
    GramData.Hexagon.Block025.half0428Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0428Plan = true :=
  (Bool.and_eq_true_iff.mp half0428_checked).2

private theorem half0429_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0429, GramData.Hexagon.Block025.half0429Geometry, half0429, half0429Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0429_check : check GramData.Hexagon.Block025.half0429 GramData.Hexagon.Block025.half0429Geometry half0429 = true :=
  (Bool.and_eq_true_iff.mp half0429_checked).1
theorem half0429_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0429.rows
    GramData.Hexagon.Block025.half0429Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0429Plan = true :=
  (Bool.and_eq_true_iff.mp half0429_checked).2

private theorem half0430_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0430, GramData.Hexagon.Block025.half0430Geometry, half0430, half0430Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0430_check : check GramData.Hexagon.Block025.half0430 GramData.Hexagon.Block025.half0430Geometry half0430 = true :=
  (Bool.and_eq_true_iff.mp half0430_checked).1
theorem half0430_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0430.rows
    GramData.Hexagon.Block025.half0430Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0430Plan = true :=
  (Bool.and_eq_true_iff.mp half0430_checked).2

private theorem half0431_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0431, GramData.Hexagon.Block025.half0431Geometry, half0431, half0431Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0431_check : check GramData.Hexagon.Block025.half0431 GramData.Hexagon.Block025.half0431Geometry half0431 = true :=
  (Bool.and_eq_true_iff.mp half0431_checked).1
theorem half0431_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0431.rows
    GramData.Hexagon.Block025.half0431Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0431Plan = true :=
  (Bool.and_eq_true_iff.mp half0431_checked).2

private theorem half0432_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0432, GramData.Hexagon.Block025.half0432Geometry, half0432, half0432Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0432_check : check GramData.Hexagon.Block025.half0432 GramData.Hexagon.Block025.half0432Geometry half0432 = true :=
  (Bool.and_eq_true_iff.mp half0432_checked).1
theorem half0432_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0432.rows
    GramData.Hexagon.Block025.half0432Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0432Plan = true :=
  (Bool.and_eq_true_iff.mp half0432_checked).2

private theorem half0433_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0433, GramData.Hexagon.Block025.half0433Geometry, half0433, half0433Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0433_check : check GramData.Hexagon.Block025.half0433 GramData.Hexagon.Block025.half0433Geometry half0433 = true :=
  (Bool.and_eq_true_iff.mp half0433_checked).1
theorem half0433_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0433.rows
    GramData.Hexagon.Block025.half0433Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0433Plan = true :=
  (Bool.and_eq_true_iff.mp half0433_checked).2

private theorem half0434_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0434, GramData.Hexagon.Block025.half0434Geometry, half0434, half0434Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0434_check : check GramData.Hexagon.Block025.half0434 GramData.Hexagon.Block025.half0434Geometry half0434 = true :=
  (Bool.and_eq_true_iff.mp half0434_checked).1
theorem half0434_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0434.rows
    GramData.Hexagon.Block025.half0434Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0434Plan = true :=
  (Bool.and_eq_true_iff.mp half0434_checked).2

private theorem half0435_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0435, GramData.Hexagon.Block025.half0435Geometry, half0435, half0435Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0435_check : check GramData.Hexagon.Block025.half0435 GramData.Hexagon.Block025.half0435Geometry half0435 = true :=
  (Bool.and_eq_true_iff.mp half0435_checked).1
theorem half0435_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0435.rows
    GramData.Hexagon.Block025.half0435Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0435Plan = true :=
  (Bool.and_eq_true_iff.mp half0435_checked).2

private theorem half0436_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0436, GramData.Hexagon.Block025.half0436Geometry, half0436, half0436Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0436_check : check GramData.Hexagon.Block025.half0436 GramData.Hexagon.Block025.half0436Geometry half0436 = true :=
  (Bool.and_eq_true_iff.mp half0436_checked).1
theorem half0436_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0436.rows
    GramData.Hexagon.Block025.half0436Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0436Plan = true :=
  (Bool.and_eq_true_iff.mp half0436_checked).2

private theorem half0437_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0437, GramData.Hexagon.Block025.half0437Geometry, half0437, half0437Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0437_check : check GramData.Hexagon.Block025.half0437 GramData.Hexagon.Block025.half0437Geometry half0437 = true :=
  (Bool.and_eq_true_iff.mp half0437_checked).1
theorem half0437_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0437.rows
    GramData.Hexagon.Block025.half0437Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0437Plan = true :=
  (Bool.and_eq_true_iff.mp half0437_checked).2

private theorem half0438_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0438, GramData.Hexagon.Block025.half0438Geometry, half0438, half0438Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0438_check : check GramData.Hexagon.Block025.half0438 GramData.Hexagon.Block025.half0438Geometry half0438 = true :=
  (Bool.and_eq_true_iff.mp half0438_checked).1
theorem half0438_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0438.rows
    GramData.Hexagon.Block025.half0438Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0438Plan = true :=
  (Bool.and_eq_true_iff.mp half0438_checked).2

private theorem half0439_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block025.half0439, GramData.Hexagon.Block025.half0439Geometry, half0439, half0439Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0439_check : check GramData.Hexagon.Block025.half0439 GramData.Hexagon.Block025.half0439Geometry half0439 = true :=
  (Bool.and_eq_true_iff.mp half0439_checked).1
theorem half0439_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block025.half0439.rows
    GramData.Hexagon.Block025.half0439Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0439Plan = true :=
  (Bool.and_eq_true_iff.mp half0439_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block025
