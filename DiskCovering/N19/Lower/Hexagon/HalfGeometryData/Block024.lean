module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block024
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block024
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block024
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gipocz 1 s1nki 1 -gjdgxt 2 -1 2 @4,1 nskv -1 s1nkk i96re 2gt6hr -2ud1cd 1 gaib7y 1 -eypl0t 1 71hxej @i,5 @q,2 -s1nkj @8,2 nskv @4,1 @m,3 \
-3lvkei 1 g51a6x @m,r -ggqcj1 1 1k12ft 1 @1y,4 @4,1 1zbtz s1nki rzevc jk2fm 2ga5n0 -22mbqq 1 geoglp @m,5 @14,4 @q,2 -1k12fu @m,3 @4,1 @m,3 -4d3pqy 1 \
fy9t9m @m,t @3o,a 230h4a 1me049 @3o,k @m,2 @3o,k @m,a @3o,c 23cztu 1mpcgc @3o,k @m,2 @3o,k @m,a @1u,4 @3o,5 2n4et -1 1k12fv @2g,1 1n1m9m @1u,8 @i,4 @18,4 \
@m,2 @4,1 @m,3 @3o,c @m,i @1u,c 2yt1uz 1f3yq9 @1u,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0408 : Certificate := decoded.getD 0 defaultCertificate
def half0408Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0409 : Certificate := decoded.getD 1 defaultCertificate
def half0409Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0410 : Certificate := decoded.getD 2 defaultCertificate
def half0410Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0411 : Certificate := decoded.getD 3 defaultCertificate
def half0411Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0412 : Certificate := decoded.getD 4 defaultCertificate
def half0412Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0413 : Certificate := decoded.getD 5 defaultCertificate
def half0413Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0414 : Certificate := decoded.getD 6 defaultCertificate
def half0414Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0415 : Certificate := decoded.getD 7 defaultCertificate
def half0415Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0416 : Certificate := decoded.getD 8 defaultCertificate
def half0416Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0417 : Certificate := decoded.getD 9 defaultCertificate
def half0417Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0418 : Certificate := decoded.getD 10 defaultCertificate
def half0418Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0419 : Certificate := decoded.getD 11 defaultCertificate
def half0419Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0420 : Certificate := decoded.getD 12 defaultCertificate
def half0420Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0421 : Certificate := decoded.getD 13 defaultCertificate
def half0421Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0422 : Certificate := decoded.getD 14 defaultCertificate
def half0422Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0423 : Certificate := decoded.getD 15 defaultCertificate
def half0423Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block024.half0408, GramData.Block024.half0408Geometry, half0408, half0408Plan⟩,
  ⟨GramData.Block024.half0409, GramData.Block024.half0409Geometry, half0409, half0409Plan⟩,
  ⟨GramData.Block024.half0410, GramData.Block024.half0410Geometry, half0410, half0410Plan⟩,
  ⟨GramData.Block024.half0411, GramData.Block024.half0411Geometry, half0411, half0411Plan⟩,
  ⟨GramData.Block024.half0412, GramData.Block024.half0412Geometry, half0412, half0412Plan⟩,
  ⟨GramData.Block024.half0413, GramData.Block024.half0413Geometry, half0413, half0413Plan⟩,
  ⟨GramData.Block024.half0414, GramData.Block024.half0414Geometry, half0414, half0414Plan⟩,
  ⟨GramData.Block024.half0415, GramData.Block024.half0415Geometry, half0415, half0415Plan⟩,
  ⟨GramData.Block024.half0416, GramData.Block024.half0416Geometry, half0416, half0416Plan⟩,
  ⟨GramData.Block024.half0417, GramData.Block024.half0417Geometry, half0417, half0417Plan⟩,
  ⟨GramData.Block024.half0418, GramData.Block024.half0418Geometry, half0418, half0418Plan⟩,
  ⟨GramData.Block024.half0419, GramData.Block024.half0419Geometry, half0419, half0419Plan⟩,
  ⟨GramData.Block024.half0420, GramData.Block024.half0420Geometry, half0420, half0420Plan⟩,
  ⟨GramData.Block024.half0421, GramData.Block024.half0421Geometry, half0421, half0421Plan⟩,
  ⟨GramData.Block024.half0422, GramData.Block024.half0422Geometry, half0422, half0422Plan⟩,
  ⟨GramData.Block024.half0423, GramData.Block024.half0423Geometry, half0423, half0423Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0408_checked : Entry.check
    ⟨GramData.Block024.half0408, GramData.Block024.half0408Geometry, half0408, half0408Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0408_check : check GramData.Block024.half0408 GramData.Block024.half0408Geometry half0408 = true :=
  (Bool.and_eq_true_iff.mp half0408_checked).1
theorem half0408_plan_check : HalfRowSemantics.check GramData.Block024.half0408.rows
    GramData.Block024.half0408Geometry HalfCapacityData.lines half0408Plan = true :=
  (Bool.and_eq_true_iff.mp half0408_checked).2

private theorem half0409_checked : Entry.check
    ⟨GramData.Block024.half0409, GramData.Block024.half0409Geometry, half0409, half0409Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0409_check : check GramData.Block024.half0409 GramData.Block024.half0409Geometry half0409 = true :=
  (Bool.and_eq_true_iff.mp half0409_checked).1
theorem half0409_plan_check : HalfRowSemantics.check GramData.Block024.half0409.rows
    GramData.Block024.half0409Geometry HalfCapacityData.lines half0409Plan = true :=
  (Bool.and_eq_true_iff.mp half0409_checked).2

private theorem half0410_checked : Entry.check
    ⟨GramData.Block024.half0410, GramData.Block024.half0410Geometry, half0410, half0410Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0410_check : check GramData.Block024.half0410 GramData.Block024.half0410Geometry half0410 = true :=
  (Bool.and_eq_true_iff.mp half0410_checked).1
theorem half0410_plan_check : HalfRowSemantics.check GramData.Block024.half0410.rows
    GramData.Block024.half0410Geometry HalfCapacityData.lines half0410Plan = true :=
  (Bool.and_eq_true_iff.mp half0410_checked).2

private theorem half0411_checked : Entry.check
    ⟨GramData.Block024.half0411, GramData.Block024.half0411Geometry, half0411, half0411Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0411_check : check GramData.Block024.half0411 GramData.Block024.half0411Geometry half0411 = true :=
  (Bool.and_eq_true_iff.mp half0411_checked).1
theorem half0411_plan_check : HalfRowSemantics.check GramData.Block024.half0411.rows
    GramData.Block024.half0411Geometry HalfCapacityData.lines half0411Plan = true :=
  (Bool.and_eq_true_iff.mp half0411_checked).2

private theorem half0412_checked : Entry.check
    ⟨GramData.Block024.half0412, GramData.Block024.half0412Geometry, half0412, half0412Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0412_check : check GramData.Block024.half0412 GramData.Block024.half0412Geometry half0412 = true :=
  (Bool.and_eq_true_iff.mp half0412_checked).1
theorem half0412_plan_check : HalfRowSemantics.check GramData.Block024.half0412.rows
    GramData.Block024.half0412Geometry HalfCapacityData.lines half0412Plan = true :=
  (Bool.and_eq_true_iff.mp half0412_checked).2

private theorem half0413_checked : Entry.check
    ⟨GramData.Block024.half0413, GramData.Block024.half0413Geometry, half0413, half0413Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0413_check : check GramData.Block024.half0413 GramData.Block024.half0413Geometry half0413 = true :=
  (Bool.and_eq_true_iff.mp half0413_checked).1
theorem half0413_plan_check : HalfRowSemantics.check GramData.Block024.half0413.rows
    GramData.Block024.half0413Geometry HalfCapacityData.lines half0413Plan = true :=
  (Bool.and_eq_true_iff.mp half0413_checked).2

private theorem half0414_checked : Entry.check
    ⟨GramData.Block024.half0414, GramData.Block024.half0414Geometry, half0414, half0414Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0414_check : check GramData.Block024.half0414 GramData.Block024.half0414Geometry half0414 = true :=
  (Bool.and_eq_true_iff.mp half0414_checked).1
theorem half0414_plan_check : HalfRowSemantics.check GramData.Block024.half0414.rows
    GramData.Block024.half0414Geometry HalfCapacityData.lines half0414Plan = true :=
  (Bool.and_eq_true_iff.mp half0414_checked).2

private theorem half0415_checked : Entry.check
    ⟨GramData.Block024.half0415, GramData.Block024.half0415Geometry, half0415, half0415Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0415_check : check GramData.Block024.half0415 GramData.Block024.half0415Geometry half0415 = true :=
  (Bool.and_eq_true_iff.mp half0415_checked).1
theorem half0415_plan_check : HalfRowSemantics.check GramData.Block024.half0415.rows
    GramData.Block024.half0415Geometry HalfCapacityData.lines half0415Plan = true :=
  (Bool.and_eq_true_iff.mp half0415_checked).2

private theorem half0416_checked : Entry.check
    ⟨GramData.Block024.half0416, GramData.Block024.half0416Geometry, half0416, half0416Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0416_check : check GramData.Block024.half0416 GramData.Block024.half0416Geometry half0416 = true :=
  (Bool.and_eq_true_iff.mp half0416_checked).1
theorem half0416_plan_check : HalfRowSemantics.check GramData.Block024.half0416.rows
    GramData.Block024.half0416Geometry HalfCapacityData.lines half0416Plan = true :=
  (Bool.and_eq_true_iff.mp half0416_checked).2

private theorem half0417_checked : Entry.check
    ⟨GramData.Block024.half0417, GramData.Block024.half0417Geometry, half0417, half0417Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0417_check : check GramData.Block024.half0417 GramData.Block024.half0417Geometry half0417 = true :=
  (Bool.and_eq_true_iff.mp half0417_checked).1
theorem half0417_plan_check : HalfRowSemantics.check GramData.Block024.half0417.rows
    GramData.Block024.half0417Geometry HalfCapacityData.lines half0417Plan = true :=
  (Bool.and_eq_true_iff.mp half0417_checked).2

private theorem half0418_checked : Entry.check
    ⟨GramData.Block024.half0418, GramData.Block024.half0418Geometry, half0418, half0418Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0418_check : check GramData.Block024.half0418 GramData.Block024.half0418Geometry half0418 = true :=
  (Bool.and_eq_true_iff.mp half0418_checked).1
theorem half0418_plan_check : HalfRowSemantics.check GramData.Block024.half0418.rows
    GramData.Block024.half0418Geometry HalfCapacityData.lines half0418Plan = true :=
  (Bool.and_eq_true_iff.mp half0418_checked).2

private theorem half0419_checked : Entry.check
    ⟨GramData.Block024.half0419, GramData.Block024.half0419Geometry, half0419, half0419Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0419_check : check GramData.Block024.half0419 GramData.Block024.half0419Geometry half0419 = true :=
  (Bool.and_eq_true_iff.mp half0419_checked).1
theorem half0419_plan_check : HalfRowSemantics.check GramData.Block024.half0419.rows
    GramData.Block024.half0419Geometry HalfCapacityData.lines half0419Plan = true :=
  (Bool.and_eq_true_iff.mp half0419_checked).2

private theorem half0420_checked : Entry.check
    ⟨GramData.Block024.half0420, GramData.Block024.half0420Geometry, half0420, half0420Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0420_check : check GramData.Block024.half0420 GramData.Block024.half0420Geometry half0420 = true :=
  (Bool.and_eq_true_iff.mp half0420_checked).1
theorem half0420_plan_check : HalfRowSemantics.check GramData.Block024.half0420.rows
    GramData.Block024.half0420Geometry HalfCapacityData.lines half0420Plan = true :=
  (Bool.and_eq_true_iff.mp half0420_checked).2

private theorem half0421_checked : Entry.check
    ⟨GramData.Block024.half0421, GramData.Block024.half0421Geometry, half0421, half0421Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0421_check : check GramData.Block024.half0421 GramData.Block024.half0421Geometry half0421 = true :=
  (Bool.and_eq_true_iff.mp half0421_checked).1
theorem half0421_plan_check : HalfRowSemantics.check GramData.Block024.half0421.rows
    GramData.Block024.half0421Geometry HalfCapacityData.lines half0421Plan = true :=
  (Bool.and_eq_true_iff.mp half0421_checked).2

private theorem half0422_checked : Entry.check
    ⟨GramData.Block024.half0422, GramData.Block024.half0422Geometry, half0422, half0422Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0422_check : check GramData.Block024.half0422 GramData.Block024.half0422Geometry half0422 = true :=
  (Bool.and_eq_true_iff.mp half0422_checked).1
theorem half0422_plan_check : HalfRowSemantics.check GramData.Block024.half0422.rows
    GramData.Block024.half0422Geometry HalfCapacityData.lines half0422Plan = true :=
  (Bool.and_eq_true_iff.mp half0422_checked).2

private theorem half0423_checked : Entry.check
    ⟨GramData.Block024.half0423, GramData.Block024.half0423Geometry, half0423, half0423Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0423_check : check GramData.Block024.half0423 GramData.Block024.half0423Geometry half0423 = true :=
  (Bool.and_eq_true_iff.mp half0423_checked).1
theorem half0423_plan_check : HalfRowSemantics.check GramData.Block024.half0423.rows
    GramData.Block024.half0423Geometry HalfCapacityData.lines half0423Plan = true :=
  (Bool.and_eq_true_iff.mp half0423_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block024
