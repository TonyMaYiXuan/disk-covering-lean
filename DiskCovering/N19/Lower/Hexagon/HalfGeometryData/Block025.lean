module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block025
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block025
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block025
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gjdgxt 2 -1 2 -ggqcj1 1 -1k12fu 1 @8,1 2n4et @4,1 1k12fv 2yt1uz 1f3yq9 -3lvkei 1 g51a6x 1 -eypl0t 1 71hxej @e,2 @m,l -gdfn56 1 2bw033 1 @m,2 \
1k12ft @4,2 3apdw @4,1 ruxnb n14b6 2e386l -1apnfc 1 ghjec5 @m,5 @14,4 @q,2 -2bw034 @m,3 @4,1 @m,3 -53zb1f 1 fq8fwk @m,r -g8ttoz 1 33k8ci @1y,5 @4,1 4ltg8 \
@4,1 ro89g rvygy 2b0ch2 -ip8p4 1 gj2w74 @2g,7 @14,2 @q,2 -33k8cj @m,3 @4,1 @m,3 -5ug6xo 1 fgxt8e @m,t @3o,a 24e9ma 1mrp8q @3o,k @m,2 @3o,k @m,a @3o,c \
263gur 1mloog @3o,k @m,2 @3o,k @m,a @1u,4 @3o,5 7wiu3 @4,1 1jj5wq 24dxcy 1oa8vs @1u,8 @32,4 @18,4 @m,2 @4,1 @m,3 @32,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0424 : Certificate := decoded.getD 0 defaultCertificate
def half0424Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0425 : Certificate := decoded.getD 1 defaultCertificate
def half0425Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0426 : Certificate := decoded.getD 2 defaultCertificate
def half0426Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0427 : Certificate := decoded.getD 3 defaultCertificate
def half0427Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0428 : Certificate := decoded.getD 4 defaultCertificate
def half0428Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0429 : Certificate := decoded.getD 5 defaultCertificate
def half0429Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0430 : Certificate := decoded.getD 6 defaultCertificate
def half0430Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0431 : Certificate := decoded.getD 7 defaultCertificate
def half0431Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0432 : Certificate := decoded.getD 8 defaultCertificate
def half0432Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0433 : Certificate := decoded.getD 9 defaultCertificate
def half0433Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0434 : Certificate := decoded.getD 10 defaultCertificate
def half0434Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0435 : Certificate := decoded.getD 11 defaultCertificate
def half0435Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0436 : Certificate := decoded.getD 12 defaultCertificate
def half0436Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0437 : Certificate := decoded.getD 13 defaultCertificate
def half0437Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0438 : Certificate := decoded.getD 14 defaultCertificate
def half0438Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0439 : Certificate := decoded.getD 15 defaultCertificate
def half0439Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block025.half0424, GramData.Block025.half0424Geometry, half0424, half0424Plan⟩,
  ⟨GramData.Block025.half0425, GramData.Block025.half0425Geometry, half0425, half0425Plan⟩,
  ⟨GramData.Block025.half0426, GramData.Block025.half0426Geometry, half0426, half0426Plan⟩,
  ⟨GramData.Block025.half0427, GramData.Block025.half0427Geometry, half0427, half0427Plan⟩,
  ⟨GramData.Block025.half0428, GramData.Block025.half0428Geometry, half0428, half0428Plan⟩,
  ⟨GramData.Block025.half0429, GramData.Block025.half0429Geometry, half0429, half0429Plan⟩,
  ⟨GramData.Block025.half0430, GramData.Block025.half0430Geometry, half0430, half0430Plan⟩,
  ⟨GramData.Block025.half0431, GramData.Block025.half0431Geometry, half0431, half0431Plan⟩,
  ⟨GramData.Block025.half0432, GramData.Block025.half0432Geometry, half0432, half0432Plan⟩,
  ⟨GramData.Block025.half0433, GramData.Block025.half0433Geometry, half0433, half0433Plan⟩,
  ⟨GramData.Block025.half0434, GramData.Block025.half0434Geometry, half0434, half0434Plan⟩,
  ⟨GramData.Block025.half0435, GramData.Block025.half0435Geometry, half0435, half0435Plan⟩,
  ⟨GramData.Block025.half0436, GramData.Block025.half0436Geometry, half0436, half0436Plan⟩,
  ⟨GramData.Block025.half0437, GramData.Block025.half0437Geometry, half0437, half0437Plan⟩,
  ⟨GramData.Block025.half0438, GramData.Block025.half0438Geometry, half0438, half0438Plan⟩,
  ⟨GramData.Block025.half0439, GramData.Block025.half0439Geometry, half0439, half0439Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0424_checked : Entry.check
    ⟨GramData.Block025.half0424, GramData.Block025.half0424Geometry, half0424, half0424Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0424_check : check GramData.Block025.half0424 GramData.Block025.half0424Geometry half0424 = true :=
  (Bool.and_eq_true_iff.mp half0424_checked).1
theorem half0424_plan_check : HalfRowSemantics.check GramData.Block025.half0424.rows
    GramData.Block025.half0424Geometry HalfCapacityData.lines half0424Plan = true :=
  (Bool.and_eq_true_iff.mp half0424_checked).2

private theorem half0425_checked : Entry.check
    ⟨GramData.Block025.half0425, GramData.Block025.half0425Geometry, half0425, half0425Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0425_check : check GramData.Block025.half0425 GramData.Block025.half0425Geometry half0425 = true :=
  (Bool.and_eq_true_iff.mp half0425_checked).1
theorem half0425_plan_check : HalfRowSemantics.check GramData.Block025.half0425.rows
    GramData.Block025.half0425Geometry HalfCapacityData.lines half0425Plan = true :=
  (Bool.and_eq_true_iff.mp half0425_checked).2

private theorem half0426_checked : Entry.check
    ⟨GramData.Block025.half0426, GramData.Block025.half0426Geometry, half0426, half0426Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0426_check : check GramData.Block025.half0426 GramData.Block025.half0426Geometry half0426 = true :=
  (Bool.and_eq_true_iff.mp half0426_checked).1
theorem half0426_plan_check : HalfRowSemantics.check GramData.Block025.half0426.rows
    GramData.Block025.half0426Geometry HalfCapacityData.lines half0426Plan = true :=
  (Bool.and_eq_true_iff.mp half0426_checked).2

private theorem half0427_checked : Entry.check
    ⟨GramData.Block025.half0427, GramData.Block025.half0427Geometry, half0427, half0427Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0427_check : check GramData.Block025.half0427 GramData.Block025.half0427Geometry half0427 = true :=
  (Bool.and_eq_true_iff.mp half0427_checked).1
theorem half0427_plan_check : HalfRowSemantics.check GramData.Block025.half0427.rows
    GramData.Block025.half0427Geometry HalfCapacityData.lines half0427Plan = true :=
  (Bool.and_eq_true_iff.mp half0427_checked).2

private theorem half0428_checked : Entry.check
    ⟨GramData.Block025.half0428, GramData.Block025.half0428Geometry, half0428, half0428Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0428_check : check GramData.Block025.half0428 GramData.Block025.half0428Geometry half0428 = true :=
  (Bool.and_eq_true_iff.mp half0428_checked).1
theorem half0428_plan_check : HalfRowSemantics.check GramData.Block025.half0428.rows
    GramData.Block025.half0428Geometry HalfCapacityData.lines half0428Plan = true :=
  (Bool.and_eq_true_iff.mp half0428_checked).2

private theorem half0429_checked : Entry.check
    ⟨GramData.Block025.half0429, GramData.Block025.half0429Geometry, half0429, half0429Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0429_check : check GramData.Block025.half0429 GramData.Block025.half0429Geometry half0429 = true :=
  (Bool.and_eq_true_iff.mp half0429_checked).1
theorem half0429_plan_check : HalfRowSemantics.check GramData.Block025.half0429.rows
    GramData.Block025.half0429Geometry HalfCapacityData.lines half0429Plan = true :=
  (Bool.and_eq_true_iff.mp half0429_checked).2

private theorem half0430_checked : Entry.check
    ⟨GramData.Block025.half0430, GramData.Block025.half0430Geometry, half0430, half0430Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0430_check : check GramData.Block025.half0430 GramData.Block025.half0430Geometry half0430 = true :=
  (Bool.and_eq_true_iff.mp half0430_checked).1
theorem half0430_plan_check : HalfRowSemantics.check GramData.Block025.half0430.rows
    GramData.Block025.half0430Geometry HalfCapacityData.lines half0430Plan = true :=
  (Bool.and_eq_true_iff.mp half0430_checked).2

private theorem half0431_checked : Entry.check
    ⟨GramData.Block025.half0431, GramData.Block025.half0431Geometry, half0431, half0431Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0431_check : check GramData.Block025.half0431 GramData.Block025.half0431Geometry half0431 = true :=
  (Bool.and_eq_true_iff.mp half0431_checked).1
theorem half0431_plan_check : HalfRowSemantics.check GramData.Block025.half0431.rows
    GramData.Block025.half0431Geometry HalfCapacityData.lines half0431Plan = true :=
  (Bool.and_eq_true_iff.mp half0431_checked).2

private theorem half0432_checked : Entry.check
    ⟨GramData.Block025.half0432, GramData.Block025.half0432Geometry, half0432, half0432Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0432_check : check GramData.Block025.half0432 GramData.Block025.half0432Geometry half0432 = true :=
  (Bool.and_eq_true_iff.mp half0432_checked).1
theorem half0432_plan_check : HalfRowSemantics.check GramData.Block025.half0432.rows
    GramData.Block025.half0432Geometry HalfCapacityData.lines half0432Plan = true :=
  (Bool.and_eq_true_iff.mp half0432_checked).2

private theorem half0433_checked : Entry.check
    ⟨GramData.Block025.half0433, GramData.Block025.half0433Geometry, half0433, half0433Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0433_check : check GramData.Block025.half0433 GramData.Block025.half0433Geometry half0433 = true :=
  (Bool.and_eq_true_iff.mp half0433_checked).1
theorem half0433_plan_check : HalfRowSemantics.check GramData.Block025.half0433.rows
    GramData.Block025.half0433Geometry HalfCapacityData.lines half0433Plan = true :=
  (Bool.and_eq_true_iff.mp half0433_checked).2

private theorem half0434_checked : Entry.check
    ⟨GramData.Block025.half0434, GramData.Block025.half0434Geometry, half0434, half0434Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0434_check : check GramData.Block025.half0434 GramData.Block025.half0434Geometry half0434 = true :=
  (Bool.and_eq_true_iff.mp half0434_checked).1
theorem half0434_plan_check : HalfRowSemantics.check GramData.Block025.half0434.rows
    GramData.Block025.half0434Geometry HalfCapacityData.lines half0434Plan = true :=
  (Bool.and_eq_true_iff.mp half0434_checked).2

private theorem half0435_checked : Entry.check
    ⟨GramData.Block025.half0435, GramData.Block025.half0435Geometry, half0435, half0435Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0435_check : check GramData.Block025.half0435 GramData.Block025.half0435Geometry half0435 = true :=
  (Bool.and_eq_true_iff.mp half0435_checked).1
theorem half0435_plan_check : HalfRowSemantics.check GramData.Block025.half0435.rows
    GramData.Block025.half0435Geometry HalfCapacityData.lines half0435Plan = true :=
  (Bool.and_eq_true_iff.mp half0435_checked).2

private theorem half0436_checked : Entry.check
    ⟨GramData.Block025.half0436, GramData.Block025.half0436Geometry, half0436, half0436Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0436_check : check GramData.Block025.half0436 GramData.Block025.half0436Geometry half0436 = true :=
  (Bool.and_eq_true_iff.mp half0436_checked).1
theorem half0436_plan_check : HalfRowSemantics.check GramData.Block025.half0436.rows
    GramData.Block025.half0436Geometry HalfCapacityData.lines half0436Plan = true :=
  (Bool.and_eq_true_iff.mp half0436_checked).2

private theorem half0437_checked : Entry.check
    ⟨GramData.Block025.half0437, GramData.Block025.half0437Geometry, half0437, half0437Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0437_check : check GramData.Block025.half0437 GramData.Block025.half0437Geometry half0437 = true :=
  (Bool.and_eq_true_iff.mp half0437_checked).1
theorem half0437_plan_check : HalfRowSemantics.check GramData.Block025.half0437.rows
    GramData.Block025.half0437Geometry HalfCapacityData.lines half0437Plan = true :=
  (Bool.and_eq_true_iff.mp half0437_checked).2

private theorem half0438_checked : Entry.check
    ⟨GramData.Block025.half0438, GramData.Block025.half0438Geometry, half0438, half0438Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0438_check : check GramData.Block025.half0438 GramData.Block025.half0438Geometry half0438 = true :=
  (Bool.and_eq_true_iff.mp half0438_checked).1
theorem half0438_plan_check : HalfRowSemantics.check GramData.Block025.half0438.rows
    GramData.Block025.half0438Geometry HalfCapacityData.lines half0438Plan = true :=
  (Bool.and_eq_true_iff.mp half0438_checked).2

private theorem half0439_checked : Entry.check
    ⟨GramData.Block025.half0439, GramData.Block025.half0439Geometry, half0439, half0439Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0439_check : check GramData.Block025.half0439 GramData.Block025.half0439Geometry half0439 = true :=
  (Bool.and_eq_true_iff.mp half0439_checked).1
theorem half0439_plan_check : HalfRowSemantics.check GramData.Block025.half0439.rows
    GramData.Block025.half0439Geometry HalfCapacityData.lines half0439Plan = true :=
  (Bool.and_eq_true_iff.mp half0439_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block025
