module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block023
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block023
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block023
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 -1k12fu 1 -gdfn56 1 -2bw034 1 @8,1 3apdw @4,1 ruxnb n14b6 2e386l -53zb1f 1 fq8fwk 1 -eypl0t 1 71hxej 1 -g8ttoz 1 33k8ci @m,3 2bw033 \
@4,2 4ltg8 @4,1 ro89g rvygy 2b0ch2 -ip8p4 1 gj2w74 @m,5 @14,4 @q,2 -33k8cj @m,3 @4,1 @m,3 -5ug6xo 1 fgxt8e @m,r @1u,4 @2k,2 1k12ft @4,2 7wiu3 @4,1 1jj5wq \
24dxcy 1oa8vs @1u,8 @32,4 @18,4 @m,2 @4,1 @m,3 @32,8 @m,m @3k,4 @1u,5 3apdw @4,1 ruxnb 24e9ma 1mrp8q -1apnfc 1 ghjec5 @18,9 @4w,8 @m,2 @1u,c @m,i @5i,c \
263gur 1mloog @5i,k @m,2 @5i,k @m,a @5i,c 2zu82k 1gggo9 @5i,k @m,2 @5i,k @m,a"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0392 : Certificate := decoded.getD 0 defaultCertificate
def half0392Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0393 : Certificate := decoded.getD 1 defaultCertificate
def half0393Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0394 : Certificate := decoded.getD 2 defaultCertificate
def half0394Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0395 : Certificate := decoded.getD 3 defaultCertificate
def half0395Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0396 : Certificate := decoded.getD 4 defaultCertificate
def half0396Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0397 : Certificate := decoded.getD 5 defaultCertificate
def half0397Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0398 : Certificate := decoded.getD 6 defaultCertificate
def half0398Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0399 : Certificate := decoded.getD 7 defaultCertificate
def half0399Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0400 : Certificate := decoded.getD 8 defaultCertificate
def half0400Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0401 : Certificate := decoded.getD 9 defaultCertificate
def half0401Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0402 : Certificate := decoded.getD 10 defaultCertificate
def half0402Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0403 : Certificate := decoded.getD 11 defaultCertificate
def half0403Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0404 : Certificate := decoded.getD 12 defaultCertificate
def half0404Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0405 : Certificate := decoded.getD 13 defaultCertificate
def half0405Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0406 : Certificate := decoded.getD 14 defaultCertificate
def half0406Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0407 : Certificate := decoded.getD 15 defaultCertificate
def half0407Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block023.half0392, GramData.Block023.half0392Geometry, half0392, half0392Plan⟩,
  ⟨GramData.Block023.half0393, GramData.Block023.half0393Geometry, half0393, half0393Plan⟩,
  ⟨GramData.Block023.half0394, GramData.Block023.half0394Geometry, half0394, half0394Plan⟩,
  ⟨GramData.Block023.half0395, GramData.Block023.half0395Geometry, half0395, half0395Plan⟩,
  ⟨GramData.Block023.half0396, GramData.Block023.half0396Geometry, half0396, half0396Plan⟩,
  ⟨GramData.Block023.half0397, GramData.Block023.half0397Geometry, half0397, half0397Plan⟩,
  ⟨GramData.Block023.half0398, GramData.Block023.half0398Geometry, half0398, half0398Plan⟩,
  ⟨GramData.Block023.half0399, GramData.Block023.half0399Geometry, half0399, half0399Plan⟩,
  ⟨GramData.Block023.half0400, GramData.Block023.half0400Geometry, half0400, half0400Plan⟩,
  ⟨GramData.Block023.half0401, GramData.Block023.half0401Geometry, half0401, half0401Plan⟩,
  ⟨GramData.Block023.half0402, GramData.Block023.half0402Geometry, half0402, half0402Plan⟩,
  ⟨GramData.Block023.half0403, GramData.Block023.half0403Geometry, half0403, half0403Plan⟩,
  ⟨GramData.Block023.half0404, GramData.Block023.half0404Geometry, half0404, half0404Plan⟩,
  ⟨GramData.Block023.half0405, GramData.Block023.half0405Geometry, half0405, half0405Plan⟩,
  ⟨GramData.Block023.half0406, GramData.Block023.half0406Geometry, half0406, half0406Plan⟩,
  ⟨GramData.Block023.half0407, GramData.Block023.half0407Geometry, half0407, half0407Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0392_checked : Entry.check
    ⟨GramData.Block023.half0392, GramData.Block023.half0392Geometry, half0392, half0392Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0392_check : check GramData.Block023.half0392 GramData.Block023.half0392Geometry half0392 = true :=
  (Bool.and_eq_true_iff.mp half0392_checked).1
theorem half0392_plan_check : HalfRowSemantics.check GramData.Block023.half0392.rows
    GramData.Block023.half0392Geometry HalfCapacityData.lines half0392Plan = true :=
  (Bool.and_eq_true_iff.mp half0392_checked).2

private theorem half0393_checked : Entry.check
    ⟨GramData.Block023.half0393, GramData.Block023.half0393Geometry, half0393, half0393Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0393_check : check GramData.Block023.half0393 GramData.Block023.half0393Geometry half0393 = true :=
  (Bool.and_eq_true_iff.mp half0393_checked).1
theorem half0393_plan_check : HalfRowSemantics.check GramData.Block023.half0393.rows
    GramData.Block023.half0393Geometry HalfCapacityData.lines half0393Plan = true :=
  (Bool.and_eq_true_iff.mp half0393_checked).2

private theorem half0394_checked : Entry.check
    ⟨GramData.Block023.half0394, GramData.Block023.half0394Geometry, half0394, half0394Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0394_check : check GramData.Block023.half0394 GramData.Block023.half0394Geometry half0394 = true :=
  (Bool.and_eq_true_iff.mp half0394_checked).1
theorem half0394_plan_check : HalfRowSemantics.check GramData.Block023.half0394.rows
    GramData.Block023.half0394Geometry HalfCapacityData.lines half0394Plan = true :=
  (Bool.and_eq_true_iff.mp half0394_checked).2

private theorem half0395_checked : Entry.check
    ⟨GramData.Block023.half0395, GramData.Block023.half0395Geometry, half0395, half0395Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0395_check : check GramData.Block023.half0395 GramData.Block023.half0395Geometry half0395 = true :=
  (Bool.and_eq_true_iff.mp half0395_checked).1
theorem half0395_plan_check : HalfRowSemantics.check GramData.Block023.half0395.rows
    GramData.Block023.half0395Geometry HalfCapacityData.lines half0395Plan = true :=
  (Bool.and_eq_true_iff.mp half0395_checked).2

private theorem half0396_checked : Entry.check
    ⟨GramData.Block023.half0396, GramData.Block023.half0396Geometry, half0396, half0396Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0396_check : check GramData.Block023.half0396 GramData.Block023.half0396Geometry half0396 = true :=
  (Bool.and_eq_true_iff.mp half0396_checked).1
theorem half0396_plan_check : HalfRowSemantics.check GramData.Block023.half0396.rows
    GramData.Block023.half0396Geometry HalfCapacityData.lines half0396Plan = true :=
  (Bool.and_eq_true_iff.mp half0396_checked).2

private theorem half0397_checked : Entry.check
    ⟨GramData.Block023.half0397, GramData.Block023.half0397Geometry, half0397, half0397Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0397_check : check GramData.Block023.half0397 GramData.Block023.half0397Geometry half0397 = true :=
  (Bool.and_eq_true_iff.mp half0397_checked).1
theorem half0397_plan_check : HalfRowSemantics.check GramData.Block023.half0397.rows
    GramData.Block023.half0397Geometry HalfCapacityData.lines half0397Plan = true :=
  (Bool.and_eq_true_iff.mp half0397_checked).2

private theorem half0398_checked : Entry.check
    ⟨GramData.Block023.half0398, GramData.Block023.half0398Geometry, half0398, half0398Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0398_check : check GramData.Block023.half0398 GramData.Block023.half0398Geometry half0398 = true :=
  (Bool.and_eq_true_iff.mp half0398_checked).1
theorem half0398_plan_check : HalfRowSemantics.check GramData.Block023.half0398.rows
    GramData.Block023.half0398Geometry HalfCapacityData.lines half0398Plan = true :=
  (Bool.and_eq_true_iff.mp half0398_checked).2

private theorem half0399_checked : Entry.check
    ⟨GramData.Block023.half0399, GramData.Block023.half0399Geometry, half0399, half0399Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0399_check : check GramData.Block023.half0399 GramData.Block023.half0399Geometry half0399 = true :=
  (Bool.and_eq_true_iff.mp half0399_checked).1
theorem half0399_plan_check : HalfRowSemantics.check GramData.Block023.half0399.rows
    GramData.Block023.half0399Geometry HalfCapacityData.lines half0399Plan = true :=
  (Bool.and_eq_true_iff.mp half0399_checked).2

private theorem half0400_checked : Entry.check
    ⟨GramData.Block023.half0400, GramData.Block023.half0400Geometry, half0400, half0400Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0400_check : check GramData.Block023.half0400 GramData.Block023.half0400Geometry half0400 = true :=
  (Bool.and_eq_true_iff.mp half0400_checked).1
theorem half0400_plan_check : HalfRowSemantics.check GramData.Block023.half0400.rows
    GramData.Block023.half0400Geometry HalfCapacityData.lines half0400Plan = true :=
  (Bool.and_eq_true_iff.mp half0400_checked).2

private theorem half0401_checked : Entry.check
    ⟨GramData.Block023.half0401, GramData.Block023.half0401Geometry, half0401, half0401Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0401_check : check GramData.Block023.half0401 GramData.Block023.half0401Geometry half0401 = true :=
  (Bool.and_eq_true_iff.mp half0401_checked).1
theorem half0401_plan_check : HalfRowSemantics.check GramData.Block023.half0401.rows
    GramData.Block023.half0401Geometry HalfCapacityData.lines half0401Plan = true :=
  (Bool.and_eq_true_iff.mp half0401_checked).2

private theorem half0402_checked : Entry.check
    ⟨GramData.Block023.half0402, GramData.Block023.half0402Geometry, half0402, half0402Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0402_check : check GramData.Block023.half0402 GramData.Block023.half0402Geometry half0402 = true :=
  (Bool.and_eq_true_iff.mp half0402_checked).1
theorem half0402_plan_check : HalfRowSemantics.check GramData.Block023.half0402.rows
    GramData.Block023.half0402Geometry HalfCapacityData.lines half0402Plan = true :=
  (Bool.and_eq_true_iff.mp half0402_checked).2

private theorem half0403_checked : Entry.check
    ⟨GramData.Block023.half0403, GramData.Block023.half0403Geometry, half0403, half0403Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0403_check : check GramData.Block023.half0403 GramData.Block023.half0403Geometry half0403 = true :=
  (Bool.and_eq_true_iff.mp half0403_checked).1
theorem half0403_plan_check : HalfRowSemantics.check GramData.Block023.half0403.rows
    GramData.Block023.half0403Geometry HalfCapacityData.lines half0403Plan = true :=
  (Bool.and_eq_true_iff.mp half0403_checked).2

private theorem half0404_checked : Entry.check
    ⟨GramData.Block023.half0404, GramData.Block023.half0404Geometry, half0404, half0404Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0404_check : check GramData.Block023.half0404 GramData.Block023.half0404Geometry half0404 = true :=
  (Bool.and_eq_true_iff.mp half0404_checked).1
theorem half0404_plan_check : HalfRowSemantics.check GramData.Block023.half0404.rows
    GramData.Block023.half0404Geometry HalfCapacityData.lines half0404Plan = true :=
  (Bool.and_eq_true_iff.mp half0404_checked).2

private theorem half0405_checked : Entry.check
    ⟨GramData.Block023.half0405, GramData.Block023.half0405Geometry, half0405, half0405Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0405_check : check GramData.Block023.half0405 GramData.Block023.half0405Geometry half0405 = true :=
  (Bool.and_eq_true_iff.mp half0405_checked).1
theorem half0405_plan_check : HalfRowSemantics.check GramData.Block023.half0405.rows
    GramData.Block023.half0405Geometry HalfCapacityData.lines half0405Plan = true :=
  (Bool.and_eq_true_iff.mp half0405_checked).2

private theorem half0406_checked : Entry.check
    ⟨GramData.Block023.half0406, GramData.Block023.half0406Geometry, half0406, half0406Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0406_check : check GramData.Block023.half0406 GramData.Block023.half0406Geometry half0406 = true :=
  (Bool.and_eq_true_iff.mp half0406_checked).1
theorem half0406_plan_check : HalfRowSemantics.check GramData.Block023.half0406.rows
    GramData.Block023.half0406Geometry HalfCapacityData.lines half0406Plan = true :=
  (Bool.and_eq_true_iff.mp half0406_checked).2

private theorem half0407_checked : Entry.check
    ⟨GramData.Block023.half0407, GramData.Block023.half0407Geometry, half0407, half0407Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0407_check : check GramData.Block023.half0407 GramData.Block023.half0407Geometry half0407 = true :=
  (Bool.and_eq_true_iff.mp half0407_checked).1
theorem half0407_plan_check : HalfRowSemantics.check GramData.Block023.half0407.rows
    GramData.Block023.half0407Geometry HalfCapacityData.lines half0407Plan = true :=
  (Bool.and_eq_true_iff.mp half0407_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block023
