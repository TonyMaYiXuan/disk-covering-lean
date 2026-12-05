module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block009
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block009
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block009
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 1k12ft 1 -gjdgxt 2 -1 2 @4,1 2n4et -1 1k12fv 0 n14b8 -22mbqq 1 geoglp 1 -eypl0t 1 71hxej @i,5 @q,2 -1k12fu @8,2 2n4et @4,1 @m,3 \
-3lvkei 1 g51a6x @m,r -g8ttoz 1 33k8ci 1 @1y,4 @4,1 7wiu3 @4,1 1jj5wq 0 xjq95 -ip8p4 1 gj2w74 @m,5 @14,4 @q,2 -33k8cj @m,3 @4,1 @m,3 -53zb1f 1 fq8fwk \
@m,r @1u,4 @3o,5 ajn8v -1 33k8ck 0 x8i55 @1u,8 @i,4 @18,4 @m,2 @4,1 @m,3 @3o,c @m,i @5i,d mzlxe @5i,l mzlxe @5i,l @m,9 -gipocz 1 s1nki @1u,6 nskv -1 \
s1nkk 0 23cwqc -2ud1cd 1 gaib7y @18,9 @q,2 -s1nkj @8,2 nskv @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 1zbtz s1nki rzevc 0 24dxcz @3o,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0162 : Certificate := decoded.getD 0 defaultCertificate
def half0162Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0163 : Certificate := decoded.getD 1 defaultCertificate
def half0163Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0164 : Certificate := decoded.getD 2 defaultCertificate
def half0164Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0165 : Certificate := decoded.getD 3 defaultCertificate
def half0165Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0166 : Certificate := decoded.getD 4 defaultCertificate
def half0166Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0167 : Certificate := decoded.getD 5 defaultCertificate
def half0167Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0168 : Certificate := decoded.getD 6 defaultCertificate
def half0168Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0169 : Certificate := decoded.getD 7 defaultCertificate
def half0169Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0170 : Certificate := decoded.getD 8 defaultCertificate
def half0170Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0171 : Certificate := decoded.getD 9 defaultCertificate
def half0171Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0172 : Certificate := decoded.getD 10 defaultCertificate
def half0172Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0173 : Certificate := decoded.getD 11 defaultCertificate
def half0173Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0174 : Certificate := decoded.getD 12 defaultCertificate
def half0174Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0175 : Certificate := decoded.getD 13 defaultCertificate
def half0175Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0176 : Certificate := decoded.getD 14 defaultCertificate
def half0176Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0177 : Certificate := decoded.getD 15 defaultCertificate
def half0177Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block009.half0162, GramData.Block009.half0162Geometry, half0162, half0162Plan⟩,
  ⟨GramData.Block009.half0163, GramData.Block009.half0163Geometry, half0163, half0163Plan⟩,
  ⟨GramData.Block009.half0164, GramData.Block009.half0164Geometry, half0164, half0164Plan⟩,
  ⟨GramData.Block009.half0165, GramData.Block009.half0165Geometry, half0165, half0165Plan⟩,
  ⟨GramData.Block009.half0166, GramData.Block009.half0166Geometry, half0166, half0166Plan⟩,
  ⟨GramData.Block009.half0167, GramData.Block009.half0167Geometry, half0167, half0167Plan⟩,
  ⟨GramData.Block009.half0168, GramData.Block009.half0168Geometry, half0168, half0168Plan⟩,
  ⟨GramData.Block009.half0169, GramData.Block009.half0169Geometry, half0169, half0169Plan⟩,
  ⟨GramData.Block009.half0170, GramData.Block009.half0170Geometry, half0170, half0170Plan⟩,
  ⟨GramData.Block009.half0171, GramData.Block009.half0171Geometry, half0171, half0171Plan⟩,
  ⟨GramData.Block009.half0172, GramData.Block009.half0172Geometry, half0172, half0172Plan⟩,
  ⟨GramData.Block009.half0173, GramData.Block009.half0173Geometry, half0173, half0173Plan⟩,
  ⟨GramData.Block009.half0174, GramData.Block009.half0174Geometry, half0174, half0174Plan⟩,
  ⟨GramData.Block009.half0175, GramData.Block009.half0175Geometry, half0175, half0175Plan⟩,
  ⟨GramData.Block009.half0176, GramData.Block009.half0176Geometry, half0176, half0176Plan⟩,
  ⟨GramData.Block009.half0177, GramData.Block009.half0177Geometry, half0177, half0177Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0162_checked : Entry.check
    ⟨GramData.Block009.half0162, GramData.Block009.half0162Geometry, half0162, half0162Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0162_check : check GramData.Block009.half0162 GramData.Block009.half0162Geometry half0162 = true :=
  (Bool.and_eq_true_iff.mp half0162_checked).1
theorem half0162_plan_check : HalfRowSemantics.check GramData.Block009.half0162.rows
    GramData.Block009.half0162Geometry HalfCapacityData.lines half0162Plan = true :=
  (Bool.and_eq_true_iff.mp half0162_checked).2

private theorem half0163_checked : Entry.check
    ⟨GramData.Block009.half0163, GramData.Block009.half0163Geometry, half0163, half0163Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0163_check : check GramData.Block009.half0163 GramData.Block009.half0163Geometry half0163 = true :=
  (Bool.and_eq_true_iff.mp half0163_checked).1
theorem half0163_plan_check : HalfRowSemantics.check GramData.Block009.half0163.rows
    GramData.Block009.half0163Geometry HalfCapacityData.lines half0163Plan = true :=
  (Bool.and_eq_true_iff.mp half0163_checked).2

private theorem half0164_checked : Entry.check
    ⟨GramData.Block009.half0164, GramData.Block009.half0164Geometry, half0164, half0164Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0164_check : check GramData.Block009.half0164 GramData.Block009.half0164Geometry half0164 = true :=
  (Bool.and_eq_true_iff.mp half0164_checked).1
theorem half0164_plan_check : HalfRowSemantics.check GramData.Block009.half0164.rows
    GramData.Block009.half0164Geometry HalfCapacityData.lines half0164Plan = true :=
  (Bool.and_eq_true_iff.mp half0164_checked).2

private theorem half0165_checked : Entry.check
    ⟨GramData.Block009.half0165, GramData.Block009.half0165Geometry, half0165, half0165Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0165_check : check GramData.Block009.half0165 GramData.Block009.half0165Geometry half0165 = true :=
  (Bool.and_eq_true_iff.mp half0165_checked).1
theorem half0165_plan_check : HalfRowSemantics.check GramData.Block009.half0165.rows
    GramData.Block009.half0165Geometry HalfCapacityData.lines half0165Plan = true :=
  (Bool.and_eq_true_iff.mp half0165_checked).2

private theorem half0166_checked : Entry.check
    ⟨GramData.Block009.half0166, GramData.Block009.half0166Geometry, half0166, half0166Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0166_check : check GramData.Block009.half0166 GramData.Block009.half0166Geometry half0166 = true :=
  (Bool.and_eq_true_iff.mp half0166_checked).1
theorem half0166_plan_check : HalfRowSemantics.check GramData.Block009.half0166.rows
    GramData.Block009.half0166Geometry HalfCapacityData.lines half0166Plan = true :=
  (Bool.and_eq_true_iff.mp half0166_checked).2

private theorem half0167_checked : Entry.check
    ⟨GramData.Block009.half0167, GramData.Block009.half0167Geometry, half0167, half0167Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0167_check : check GramData.Block009.half0167 GramData.Block009.half0167Geometry half0167 = true :=
  (Bool.and_eq_true_iff.mp half0167_checked).1
theorem half0167_plan_check : HalfRowSemantics.check GramData.Block009.half0167.rows
    GramData.Block009.half0167Geometry HalfCapacityData.lines half0167Plan = true :=
  (Bool.and_eq_true_iff.mp half0167_checked).2

private theorem half0168_checked : Entry.check
    ⟨GramData.Block009.half0168, GramData.Block009.half0168Geometry, half0168, half0168Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0168_check : check GramData.Block009.half0168 GramData.Block009.half0168Geometry half0168 = true :=
  (Bool.and_eq_true_iff.mp half0168_checked).1
theorem half0168_plan_check : HalfRowSemantics.check GramData.Block009.half0168.rows
    GramData.Block009.half0168Geometry HalfCapacityData.lines half0168Plan = true :=
  (Bool.and_eq_true_iff.mp half0168_checked).2

private theorem half0169_checked : Entry.check
    ⟨GramData.Block009.half0169, GramData.Block009.half0169Geometry, half0169, half0169Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0169_check : check GramData.Block009.half0169 GramData.Block009.half0169Geometry half0169 = true :=
  (Bool.and_eq_true_iff.mp half0169_checked).1
theorem half0169_plan_check : HalfRowSemantics.check GramData.Block009.half0169.rows
    GramData.Block009.half0169Geometry HalfCapacityData.lines half0169Plan = true :=
  (Bool.and_eq_true_iff.mp half0169_checked).2

private theorem half0170_checked : Entry.check
    ⟨GramData.Block009.half0170, GramData.Block009.half0170Geometry, half0170, half0170Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0170_check : check GramData.Block009.half0170 GramData.Block009.half0170Geometry half0170 = true :=
  (Bool.and_eq_true_iff.mp half0170_checked).1
theorem half0170_plan_check : HalfRowSemantics.check GramData.Block009.half0170.rows
    GramData.Block009.half0170Geometry HalfCapacityData.lines half0170Plan = true :=
  (Bool.and_eq_true_iff.mp half0170_checked).2

private theorem half0171_checked : Entry.check
    ⟨GramData.Block009.half0171, GramData.Block009.half0171Geometry, half0171, half0171Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0171_check : check GramData.Block009.half0171 GramData.Block009.half0171Geometry half0171 = true :=
  (Bool.and_eq_true_iff.mp half0171_checked).1
theorem half0171_plan_check : HalfRowSemantics.check GramData.Block009.half0171.rows
    GramData.Block009.half0171Geometry HalfCapacityData.lines half0171Plan = true :=
  (Bool.and_eq_true_iff.mp half0171_checked).2

private theorem half0172_checked : Entry.check
    ⟨GramData.Block009.half0172, GramData.Block009.half0172Geometry, half0172, half0172Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0172_check : check GramData.Block009.half0172 GramData.Block009.half0172Geometry half0172 = true :=
  (Bool.and_eq_true_iff.mp half0172_checked).1
theorem half0172_plan_check : HalfRowSemantics.check GramData.Block009.half0172.rows
    GramData.Block009.half0172Geometry HalfCapacityData.lines half0172Plan = true :=
  (Bool.and_eq_true_iff.mp half0172_checked).2

private theorem half0173_checked : Entry.check
    ⟨GramData.Block009.half0173, GramData.Block009.half0173Geometry, half0173, half0173Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0173_check : check GramData.Block009.half0173 GramData.Block009.half0173Geometry half0173 = true :=
  (Bool.and_eq_true_iff.mp half0173_checked).1
theorem half0173_plan_check : HalfRowSemantics.check GramData.Block009.half0173.rows
    GramData.Block009.half0173Geometry HalfCapacityData.lines half0173Plan = true :=
  (Bool.and_eq_true_iff.mp half0173_checked).2

private theorem half0174_checked : Entry.check
    ⟨GramData.Block009.half0174, GramData.Block009.half0174Geometry, half0174, half0174Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0174_check : check GramData.Block009.half0174 GramData.Block009.half0174Geometry half0174 = true :=
  (Bool.and_eq_true_iff.mp half0174_checked).1
theorem half0174_plan_check : HalfRowSemantics.check GramData.Block009.half0174.rows
    GramData.Block009.half0174Geometry HalfCapacityData.lines half0174Plan = true :=
  (Bool.and_eq_true_iff.mp half0174_checked).2

private theorem half0175_checked : Entry.check
    ⟨GramData.Block009.half0175, GramData.Block009.half0175Geometry, half0175, half0175Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0175_check : check GramData.Block009.half0175 GramData.Block009.half0175Geometry half0175 = true :=
  (Bool.and_eq_true_iff.mp half0175_checked).1
theorem half0175_plan_check : HalfRowSemantics.check GramData.Block009.half0175.rows
    GramData.Block009.half0175Geometry HalfCapacityData.lines half0175Plan = true :=
  (Bool.and_eq_true_iff.mp half0175_checked).2

private theorem half0176_checked : Entry.check
    ⟨GramData.Block009.half0176, GramData.Block009.half0176Geometry, half0176, half0176Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0176_check : check GramData.Block009.half0176 GramData.Block009.half0176Geometry half0176 = true :=
  (Bool.and_eq_true_iff.mp half0176_checked).1
theorem half0176_plan_check : HalfRowSemantics.check GramData.Block009.half0176.rows
    GramData.Block009.half0176Geometry HalfCapacityData.lines half0176Plan = true :=
  (Bool.and_eq_true_iff.mp half0176_checked).2

private theorem half0177_checked : Entry.check
    ⟨GramData.Block009.half0177, GramData.Block009.half0177Geometry, half0177, half0177Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0177_check : check GramData.Block009.half0177 GramData.Block009.half0177Geometry half0177 = true :=
  (Bool.and_eq_true_iff.mp half0177_checked).1
theorem half0177_plan_check : HalfRowSemantics.check GramData.Block009.half0177.rows
    GramData.Block009.half0177Geometry HalfCapacityData.lines half0177Plan = true :=
  (Bool.and_eq_true_iff.mp half0177_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block009
