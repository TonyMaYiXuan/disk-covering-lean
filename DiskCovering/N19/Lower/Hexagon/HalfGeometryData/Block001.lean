module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block001
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block001
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block001
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 -1k12fu 1 -g8ttoz 1 -33k8cj 1 @8,1 7wiu3 @4,1 1jj5wq 0 xjq95 -53zb1f 1 fq8fwk 1 -eypl0t 1 71hxej @e,2 @m,n 1k12ft 1 -gjdgxt 2 -1 2 \
@4,1 2n4et -1 1k12fv 0 24d8u6 -22mbqq 1 geoglp @m,5 @i,4 @1c,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r @1u,d 24dxcz @1u,l @m,1 @1u,l @m,9 @1u,c i96re 2hkmmy \
@1u,k @m,2 @1u,k @m,a @60,2 33k8ci @1y,5 @64,2 @4,1 @64,2 28bezq -ip8p4 1 gj2w74 @6q,i @m,1 @7c,l @m,9 @1u,d 28e195 @1u,l @m,1 @18,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0022 : Certificate := decoded.getD 0 defaultCertificate
def half0022Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0023 : Certificate := decoded.getD 1 defaultCertificate
def half0023Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0024 : Certificate := decoded.getD 2 defaultCertificate
def half0024Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0025 : Certificate := decoded.getD 3 defaultCertificate
def half0025Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0026 : Certificate := decoded.getD 4 defaultCertificate
def half0026Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0027 : Certificate := decoded.getD 5 defaultCertificate
def half0027Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0028 : Certificate := decoded.getD 6 defaultCertificate
def half0028Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0029 : Certificate := decoded.getD 7 defaultCertificate
def half0029Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0030 : Certificate := decoded.getD 8 defaultCertificate
def half0030Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0031 : Certificate := decoded.getD 9 defaultCertificate
def half0031Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0032 : Certificate := decoded.getD 10 defaultCertificate
def half0032Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0033 : Certificate := decoded.getD 11 defaultCertificate
def half0033Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0034 : Certificate := decoded.getD 12 defaultCertificate
def half0034Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0035 : Certificate := decoded.getD 13 defaultCertificate
def half0035Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0036 : Certificate := decoded.getD 14 defaultCertificate
def half0036Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0037 : Certificate := decoded.getD 15 defaultCertificate
def half0037Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block001.half0022, GramData.Block001.half0022Geometry, half0022, half0022Plan⟩,
  ⟨GramData.Block001.half0023, GramData.Block001.half0023Geometry, half0023, half0023Plan⟩,
  ⟨GramData.Block001.half0024, GramData.Block001.half0024Geometry, half0024, half0024Plan⟩,
  ⟨GramData.Block001.half0025, GramData.Block001.half0025Geometry, half0025, half0025Plan⟩,
  ⟨GramData.Block001.half0026, GramData.Block001.half0026Geometry, half0026, half0026Plan⟩,
  ⟨GramData.Block001.half0027, GramData.Block001.half0027Geometry, half0027, half0027Plan⟩,
  ⟨GramData.Block001.half0028, GramData.Block001.half0028Geometry, half0028, half0028Plan⟩,
  ⟨GramData.Block001.half0029, GramData.Block001.half0029Geometry, half0029, half0029Plan⟩,
  ⟨GramData.Block001.half0030, GramData.Block001.half0030Geometry, half0030, half0030Plan⟩,
  ⟨GramData.Block001.half0031, GramData.Block001.half0031Geometry, half0031, half0031Plan⟩,
  ⟨GramData.Block001.half0032, GramData.Block001.half0032Geometry, half0032, half0032Plan⟩,
  ⟨GramData.Block001.half0033, GramData.Block001.half0033Geometry, half0033, half0033Plan⟩,
  ⟨GramData.Block001.half0034, GramData.Block001.half0034Geometry, half0034, half0034Plan⟩,
  ⟨GramData.Block001.half0035, GramData.Block001.half0035Geometry, half0035, half0035Plan⟩,
  ⟨GramData.Block001.half0036, GramData.Block001.half0036Geometry, half0036, half0036Plan⟩,
  ⟨GramData.Block001.half0037, GramData.Block001.half0037Geometry, half0037, half0037Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0022_checked : Entry.check
    ⟨GramData.Block001.half0022, GramData.Block001.half0022Geometry, half0022, half0022Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0022_check : check GramData.Block001.half0022 GramData.Block001.half0022Geometry half0022 = true :=
  (Bool.and_eq_true_iff.mp half0022_checked).1
theorem half0022_plan_check : HalfRowSemantics.check GramData.Block001.half0022.rows
    GramData.Block001.half0022Geometry HalfCapacityData.lines half0022Plan = true :=
  (Bool.and_eq_true_iff.mp half0022_checked).2

private theorem half0023_checked : Entry.check
    ⟨GramData.Block001.half0023, GramData.Block001.half0023Geometry, half0023, half0023Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0023_check : check GramData.Block001.half0023 GramData.Block001.half0023Geometry half0023 = true :=
  (Bool.and_eq_true_iff.mp half0023_checked).1
theorem half0023_plan_check : HalfRowSemantics.check GramData.Block001.half0023.rows
    GramData.Block001.half0023Geometry HalfCapacityData.lines half0023Plan = true :=
  (Bool.and_eq_true_iff.mp half0023_checked).2

private theorem half0024_checked : Entry.check
    ⟨GramData.Block001.half0024, GramData.Block001.half0024Geometry, half0024, half0024Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0024_check : check GramData.Block001.half0024 GramData.Block001.half0024Geometry half0024 = true :=
  (Bool.and_eq_true_iff.mp half0024_checked).1
theorem half0024_plan_check : HalfRowSemantics.check GramData.Block001.half0024.rows
    GramData.Block001.half0024Geometry HalfCapacityData.lines half0024Plan = true :=
  (Bool.and_eq_true_iff.mp half0024_checked).2

private theorem half0025_checked : Entry.check
    ⟨GramData.Block001.half0025, GramData.Block001.half0025Geometry, half0025, half0025Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0025_check : check GramData.Block001.half0025 GramData.Block001.half0025Geometry half0025 = true :=
  (Bool.and_eq_true_iff.mp half0025_checked).1
theorem half0025_plan_check : HalfRowSemantics.check GramData.Block001.half0025.rows
    GramData.Block001.half0025Geometry HalfCapacityData.lines half0025Plan = true :=
  (Bool.and_eq_true_iff.mp half0025_checked).2

private theorem half0026_checked : Entry.check
    ⟨GramData.Block001.half0026, GramData.Block001.half0026Geometry, half0026, half0026Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0026_check : check GramData.Block001.half0026 GramData.Block001.half0026Geometry half0026 = true :=
  (Bool.and_eq_true_iff.mp half0026_checked).1
theorem half0026_plan_check : HalfRowSemantics.check GramData.Block001.half0026.rows
    GramData.Block001.half0026Geometry HalfCapacityData.lines half0026Plan = true :=
  (Bool.and_eq_true_iff.mp half0026_checked).2

private theorem half0027_checked : Entry.check
    ⟨GramData.Block001.half0027, GramData.Block001.half0027Geometry, half0027, half0027Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0027_check : check GramData.Block001.half0027 GramData.Block001.half0027Geometry half0027 = true :=
  (Bool.and_eq_true_iff.mp half0027_checked).1
theorem half0027_plan_check : HalfRowSemantics.check GramData.Block001.half0027.rows
    GramData.Block001.half0027Geometry HalfCapacityData.lines half0027Plan = true :=
  (Bool.and_eq_true_iff.mp half0027_checked).2

private theorem half0028_checked : Entry.check
    ⟨GramData.Block001.half0028, GramData.Block001.half0028Geometry, half0028, half0028Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0028_check : check GramData.Block001.half0028 GramData.Block001.half0028Geometry half0028 = true :=
  (Bool.and_eq_true_iff.mp half0028_checked).1
theorem half0028_plan_check : HalfRowSemantics.check GramData.Block001.half0028.rows
    GramData.Block001.half0028Geometry HalfCapacityData.lines half0028Plan = true :=
  (Bool.and_eq_true_iff.mp half0028_checked).2

private theorem half0029_checked : Entry.check
    ⟨GramData.Block001.half0029, GramData.Block001.half0029Geometry, half0029, half0029Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0029_check : check GramData.Block001.half0029 GramData.Block001.half0029Geometry half0029 = true :=
  (Bool.and_eq_true_iff.mp half0029_checked).1
theorem half0029_plan_check : HalfRowSemantics.check GramData.Block001.half0029.rows
    GramData.Block001.half0029Geometry HalfCapacityData.lines half0029Plan = true :=
  (Bool.and_eq_true_iff.mp half0029_checked).2

private theorem half0030_checked : Entry.check
    ⟨GramData.Block001.half0030, GramData.Block001.half0030Geometry, half0030, half0030Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0030_check : check GramData.Block001.half0030 GramData.Block001.half0030Geometry half0030 = true :=
  (Bool.and_eq_true_iff.mp half0030_checked).1
theorem half0030_plan_check : HalfRowSemantics.check GramData.Block001.half0030.rows
    GramData.Block001.half0030Geometry HalfCapacityData.lines half0030Plan = true :=
  (Bool.and_eq_true_iff.mp half0030_checked).2

private theorem half0031_checked : Entry.check
    ⟨GramData.Block001.half0031, GramData.Block001.half0031Geometry, half0031, half0031Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0031_check : check GramData.Block001.half0031 GramData.Block001.half0031Geometry half0031 = true :=
  (Bool.and_eq_true_iff.mp half0031_checked).1
theorem half0031_plan_check : HalfRowSemantics.check GramData.Block001.half0031.rows
    GramData.Block001.half0031Geometry HalfCapacityData.lines half0031Plan = true :=
  (Bool.and_eq_true_iff.mp half0031_checked).2

private theorem half0032_checked : Entry.check
    ⟨GramData.Block001.half0032, GramData.Block001.half0032Geometry, half0032, half0032Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0032_check : check GramData.Block001.half0032 GramData.Block001.half0032Geometry half0032 = true :=
  (Bool.and_eq_true_iff.mp half0032_checked).1
theorem half0032_plan_check : HalfRowSemantics.check GramData.Block001.half0032.rows
    GramData.Block001.half0032Geometry HalfCapacityData.lines half0032Plan = true :=
  (Bool.and_eq_true_iff.mp half0032_checked).2

private theorem half0033_checked : Entry.check
    ⟨GramData.Block001.half0033, GramData.Block001.half0033Geometry, half0033, half0033Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0033_check : check GramData.Block001.half0033 GramData.Block001.half0033Geometry half0033 = true :=
  (Bool.and_eq_true_iff.mp half0033_checked).1
theorem half0033_plan_check : HalfRowSemantics.check GramData.Block001.half0033.rows
    GramData.Block001.half0033Geometry HalfCapacityData.lines half0033Plan = true :=
  (Bool.and_eq_true_iff.mp half0033_checked).2

private theorem half0034_checked : Entry.check
    ⟨GramData.Block001.half0034, GramData.Block001.half0034Geometry, half0034, half0034Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0034_check : check GramData.Block001.half0034 GramData.Block001.half0034Geometry half0034 = true :=
  (Bool.and_eq_true_iff.mp half0034_checked).1
theorem half0034_plan_check : HalfRowSemantics.check GramData.Block001.half0034.rows
    GramData.Block001.half0034Geometry HalfCapacityData.lines half0034Plan = true :=
  (Bool.and_eq_true_iff.mp half0034_checked).2

private theorem half0035_checked : Entry.check
    ⟨GramData.Block001.half0035, GramData.Block001.half0035Geometry, half0035, half0035Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0035_check : check GramData.Block001.half0035 GramData.Block001.half0035Geometry half0035 = true :=
  (Bool.and_eq_true_iff.mp half0035_checked).1
theorem half0035_plan_check : HalfRowSemantics.check GramData.Block001.half0035.rows
    GramData.Block001.half0035Geometry HalfCapacityData.lines half0035Plan = true :=
  (Bool.and_eq_true_iff.mp half0035_checked).2

private theorem half0036_checked : Entry.check
    ⟨GramData.Block001.half0036, GramData.Block001.half0036Geometry, half0036, half0036Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0036_check : check GramData.Block001.half0036 GramData.Block001.half0036Geometry half0036 = true :=
  (Bool.and_eq_true_iff.mp half0036_checked).1
theorem half0036_plan_check : HalfRowSemantics.check GramData.Block001.half0036.rows
    GramData.Block001.half0036Geometry HalfCapacityData.lines half0036Plan = true :=
  (Bool.and_eq_true_iff.mp half0036_checked).2

private theorem half0037_checked : Entry.check
    ⟨GramData.Block001.half0037, GramData.Block001.half0037Geometry, half0037, half0037Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0037_check : check GramData.Block001.half0037 GramData.Block001.half0037Geometry half0037 = true :=
  (Bool.and_eq_true_iff.mp half0037_checked).1
theorem half0037_plan_check : HalfRowSemantics.check GramData.Block001.half0037.rows
    GramData.Block001.half0037Geometry HalfCapacityData.lines half0037Plan = true :=
  (Bool.and_eq_true_iff.mp half0037_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block001
