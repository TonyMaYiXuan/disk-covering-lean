module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block010
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block010
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block010
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gipocz 1 -s1nkj 1 -ggqcj1 1 -1k12fu 1 @8,1 1zbtz @4,1 rzevc 0 24dxcz -4d3pqy 1 fy9t9m 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 1k12ft 1 -gjdgxt 2 -1 \
2 @4,1 2n4et -1 1k12fv 0 24d8u6 -22mbqq 1 geoglp @m,5 @i,4 @18,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r @2g,2 s1nki @1u,6 nskv -1 s1nkk i96re 2gt2t4 \
-2ud1cd 1 gaib7y @18,9 @36,4 @m,2 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4a,2 s1nki rzevc jjmh5 2ga6x7 @3o,8 @4w,c @m,2 @5i,k @m,a -g8ttoz 1 33k8ci @1y,5 @4,1 \
7wiu3 @4,1 1jj5wq 0 xfj4r -ip8p4 1 gj2w74 @2g,7 @14,2 @q,2 -33k8cj @m,3 @4,1 @m,3 -53zb1f 1 fq8fwk @m,r -gdfn56 1 2bw033 @1u,6 3apdw @4,1 ruxnb 0 262pqt \
-1apnfc 1 ghjec5 @18,9 @q,2 -2bw034 @m,3 @4,1 @m,3 @18,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0178 : Certificate := decoded.getD 0 defaultCertificate
def half0178Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0179 : Certificate := decoded.getD 1 defaultCertificate
def half0179Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0180 : Certificate := decoded.getD 2 defaultCertificate
def half0180Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0181 : Certificate := decoded.getD 3 defaultCertificate
def half0181Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0182 : Certificate := decoded.getD 4 defaultCertificate
def half0182Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0183 : Certificate := decoded.getD 5 defaultCertificate
def half0183Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0184 : Certificate := decoded.getD 6 defaultCertificate
def half0184Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0185 : Certificate := decoded.getD 7 defaultCertificate
def half0185Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0186 : Certificate := decoded.getD 8 defaultCertificate
def half0186Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0187 : Certificate := decoded.getD 9 defaultCertificate
def half0187Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0188 : Certificate := decoded.getD 10 defaultCertificate
def half0188Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0189 : Certificate := decoded.getD 11 defaultCertificate
def half0189Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0190 : Certificate := decoded.getD 12 defaultCertificate
def half0190Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0191 : Certificate := decoded.getD 13 defaultCertificate
def half0191Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0192 : Certificate := decoded.getD 14 defaultCertificate
def half0192Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0193 : Certificate := decoded.getD 15 defaultCertificate
def half0193Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block010.half0178, GramData.Block010.half0178Geometry, half0178, half0178Plan⟩,
  ⟨GramData.Block010.half0179, GramData.Block010.half0179Geometry, half0179, half0179Plan⟩,
  ⟨GramData.Block010.half0180, GramData.Block010.half0180Geometry, half0180, half0180Plan⟩,
  ⟨GramData.Block010.half0181, GramData.Block010.half0181Geometry, half0181, half0181Plan⟩,
  ⟨GramData.Block010.half0182, GramData.Block010.half0182Geometry, half0182, half0182Plan⟩,
  ⟨GramData.Block010.half0183, GramData.Block010.half0183Geometry, half0183, half0183Plan⟩,
  ⟨GramData.Block010.half0184, GramData.Block010.half0184Geometry, half0184, half0184Plan⟩,
  ⟨GramData.Block010.half0185, GramData.Block010.half0185Geometry, half0185, half0185Plan⟩,
  ⟨GramData.Block010.half0186, GramData.Block010.half0186Geometry, half0186, half0186Plan⟩,
  ⟨GramData.Block010.half0187, GramData.Block010.half0187Geometry, half0187, half0187Plan⟩,
  ⟨GramData.Block010.half0188, GramData.Block010.half0188Geometry, half0188, half0188Plan⟩,
  ⟨GramData.Block010.half0189, GramData.Block010.half0189Geometry, half0189, half0189Plan⟩,
  ⟨GramData.Block010.half0190, GramData.Block010.half0190Geometry, half0190, half0190Plan⟩,
  ⟨GramData.Block010.half0191, GramData.Block010.half0191Geometry, half0191, half0191Plan⟩,
  ⟨GramData.Block010.half0192, GramData.Block010.half0192Geometry, half0192, half0192Plan⟩,
  ⟨GramData.Block010.half0193, GramData.Block010.half0193Geometry, half0193, half0193Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0178_checked : Entry.check
    ⟨GramData.Block010.half0178, GramData.Block010.half0178Geometry, half0178, half0178Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0178_check : check GramData.Block010.half0178 GramData.Block010.half0178Geometry half0178 = true :=
  (Bool.and_eq_true_iff.mp half0178_checked).1
theorem half0178_plan_check : HalfRowSemantics.check GramData.Block010.half0178.rows
    GramData.Block010.half0178Geometry HalfCapacityData.lines half0178Plan = true :=
  (Bool.and_eq_true_iff.mp half0178_checked).2

private theorem half0179_checked : Entry.check
    ⟨GramData.Block010.half0179, GramData.Block010.half0179Geometry, half0179, half0179Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0179_check : check GramData.Block010.half0179 GramData.Block010.half0179Geometry half0179 = true :=
  (Bool.and_eq_true_iff.mp half0179_checked).1
theorem half0179_plan_check : HalfRowSemantics.check GramData.Block010.half0179.rows
    GramData.Block010.half0179Geometry HalfCapacityData.lines half0179Plan = true :=
  (Bool.and_eq_true_iff.mp half0179_checked).2

private theorem half0180_checked : Entry.check
    ⟨GramData.Block010.half0180, GramData.Block010.half0180Geometry, half0180, half0180Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0180_check : check GramData.Block010.half0180 GramData.Block010.half0180Geometry half0180 = true :=
  (Bool.and_eq_true_iff.mp half0180_checked).1
theorem half0180_plan_check : HalfRowSemantics.check GramData.Block010.half0180.rows
    GramData.Block010.half0180Geometry HalfCapacityData.lines half0180Plan = true :=
  (Bool.and_eq_true_iff.mp half0180_checked).2

private theorem half0181_checked : Entry.check
    ⟨GramData.Block010.half0181, GramData.Block010.half0181Geometry, half0181, half0181Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0181_check : check GramData.Block010.half0181 GramData.Block010.half0181Geometry half0181 = true :=
  (Bool.and_eq_true_iff.mp half0181_checked).1
theorem half0181_plan_check : HalfRowSemantics.check GramData.Block010.half0181.rows
    GramData.Block010.half0181Geometry HalfCapacityData.lines half0181Plan = true :=
  (Bool.and_eq_true_iff.mp half0181_checked).2

private theorem half0182_checked : Entry.check
    ⟨GramData.Block010.half0182, GramData.Block010.half0182Geometry, half0182, half0182Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0182_check : check GramData.Block010.half0182 GramData.Block010.half0182Geometry half0182 = true :=
  (Bool.and_eq_true_iff.mp half0182_checked).1
theorem half0182_plan_check : HalfRowSemantics.check GramData.Block010.half0182.rows
    GramData.Block010.half0182Geometry HalfCapacityData.lines half0182Plan = true :=
  (Bool.and_eq_true_iff.mp half0182_checked).2

private theorem half0183_checked : Entry.check
    ⟨GramData.Block010.half0183, GramData.Block010.half0183Geometry, half0183, half0183Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0183_check : check GramData.Block010.half0183 GramData.Block010.half0183Geometry half0183 = true :=
  (Bool.and_eq_true_iff.mp half0183_checked).1
theorem half0183_plan_check : HalfRowSemantics.check GramData.Block010.half0183.rows
    GramData.Block010.half0183Geometry HalfCapacityData.lines half0183Plan = true :=
  (Bool.and_eq_true_iff.mp half0183_checked).2

private theorem half0184_checked : Entry.check
    ⟨GramData.Block010.half0184, GramData.Block010.half0184Geometry, half0184, half0184Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0184_check : check GramData.Block010.half0184 GramData.Block010.half0184Geometry half0184 = true :=
  (Bool.and_eq_true_iff.mp half0184_checked).1
theorem half0184_plan_check : HalfRowSemantics.check GramData.Block010.half0184.rows
    GramData.Block010.half0184Geometry HalfCapacityData.lines half0184Plan = true :=
  (Bool.and_eq_true_iff.mp half0184_checked).2

private theorem half0185_checked : Entry.check
    ⟨GramData.Block010.half0185, GramData.Block010.half0185Geometry, half0185, half0185Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0185_check : check GramData.Block010.half0185 GramData.Block010.half0185Geometry half0185 = true :=
  (Bool.and_eq_true_iff.mp half0185_checked).1
theorem half0185_plan_check : HalfRowSemantics.check GramData.Block010.half0185.rows
    GramData.Block010.half0185Geometry HalfCapacityData.lines half0185Plan = true :=
  (Bool.and_eq_true_iff.mp half0185_checked).2

private theorem half0186_checked : Entry.check
    ⟨GramData.Block010.half0186, GramData.Block010.half0186Geometry, half0186, half0186Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0186_check : check GramData.Block010.half0186 GramData.Block010.half0186Geometry half0186 = true :=
  (Bool.and_eq_true_iff.mp half0186_checked).1
theorem half0186_plan_check : HalfRowSemantics.check GramData.Block010.half0186.rows
    GramData.Block010.half0186Geometry HalfCapacityData.lines half0186Plan = true :=
  (Bool.and_eq_true_iff.mp half0186_checked).2

private theorem half0187_checked : Entry.check
    ⟨GramData.Block010.half0187, GramData.Block010.half0187Geometry, half0187, half0187Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0187_check : check GramData.Block010.half0187 GramData.Block010.half0187Geometry half0187 = true :=
  (Bool.and_eq_true_iff.mp half0187_checked).1
theorem half0187_plan_check : HalfRowSemantics.check GramData.Block010.half0187.rows
    GramData.Block010.half0187Geometry HalfCapacityData.lines half0187Plan = true :=
  (Bool.and_eq_true_iff.mp half0187_checked).2

private theorem half0188_checked : Entry.check
    ⟨GramData.Block010.half0188, GramData.Block010.half0188Geometry, half0188, half0188Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0188_check : check GramData.Block010.half0188 GramData.Block010.half0188Geometry half0188 = true :=
  (Bool.and_eq_true_iff.mp half0188_checked).1
theorem half0188_plan_check : HalfRowSemantics.check GramData.Block010.half0188.rows
    GramData.Block010.half0188Geometry HalfCapacityData.lines half0188Plan = true :=
  (Bool.and_eq_true_iff.mp half0188_checked).2

private theorem half0189_checked : Entry.check
    ⟨GramData.Block010.half0189, GramData.Block010.half0189Geometry, half0189, half0189Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0189_check : check GramData.Block010.half0189 GramData.Block010.half0189Geometry half0189 = true :=
  (Bool.and_eq_true_iff.mp half0189_checked).1
theorem half0189_plan_check : HalfRowSemantics.check GramData.Block010.half0189.rows
    GramData.Block010.half0189Geometry HalfCapacityData.lines half0189Plan = true :=
  (Bool.and_eq_true_iff.mp half0189_checked).2

private theorem half0190_checked : Entry.check
    ⟨GramData.Block010.half0190, GramData.Block010.half0190Geometry, half0190, half0190Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0190_check : check GramData.Block010.half0190 GramData.Block010.half0190Geometry half0190 = true :=
  (Bool.and_eq_true_iff.mp half0190_checked).1
theorem half0190_plan_check : HalfRowSemantics.check GramData.Block010.half0190.rows
    GramData.Block010.half0190Geometry HalfCapacityData.lines half0190Plan = true :=
  (Bool.and_eq_true_iff.mp half0190_checked).2

private theorem half0191_checked : Entry.check
    ⟨GramData.Block010.half0191, GramData.Block010.half0191Geometry, half0191, half0191Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0191_check : check GramData.Block010.half0191 GramData.Block010.half0191Geometry half0191 = true :=
  (Bool.and_eq_true_iff.mp half0191_checked).1
theorem half0191_plan_check : HalfRowSemantics.check GramData.Block010.half0191.rows
    GramData.Block010.half0191Geometry HalfCapacityData.lines half0191Plan = true :=
  (Bool.and_eq_true_iff.mp half0191_checked).2

private theorem half0192_checked : Entry.check
    ⟨GramData.Block010.half0192, GramData.Block010.half0192Geometry, half0192, half0192Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0192_check : check GramData.Block010.half0192 GramData.Block010.half0192Geometry half0192 = true :=
  (Bool.and_eq_true_iff.mp half0192_checked).1
theorem half0192_plan_check : HalfRowSemantics.check GramData.Block010.half0192.rows
    GramData.Block010.half0192Geometry HalfCapacityData.lines half0192Plan = true :=
  (Bool.and_eq_true_iff.mp half0192_checked).2

private theorem half0193_checked : Entry.check
    ⟨GramData.Block010.half0193, GramData.Block010.half0193Geometry, half0193, half0193Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0193_check : check GramData.Block010.half0193 GramData.Block010.half0193Geometry half0193 = true :=
  (Bool.and_eq_true_iff.mp half0193_checked).1
theorem half0193_plan_check : HalfRowSemantics.check GramData.Block010.half0193.rows
    GramData.Block010.half0193Geometry HalfCapacityData.lines half0193Plan = true :=
  (Bool.and_eq_true_iff.mp half0193_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block010
