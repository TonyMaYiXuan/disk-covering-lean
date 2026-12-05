module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block013
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block013
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block013
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fvqfcm 1 -4m3qwz 1 @8,1 d3ece @4,1 1ijikh 0 2ekgjw -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 4m3qwy @q,3 33k8ci \
@m,3 @4,1 @m,1 xfj4p 2acbua 11dth3 1 gi76co @18,h @m,2 @1u,k @m,a -fdkc4m 1 6366q0 @1y,5 @4,1 i6381 @4,1 1h2ft3 0 1nduy9 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 \
-6366q1 @m,3 @4,1 @m,3 -7ytnij 1 ehqak8 @m,r @1u,d 2n0r6w @1u,l @m,1 @1u,l @m,9 @1u,d 3efzfy @1u,l @m,1 @1u,l @m,9 @78,4 -gjdgxt 2 -1 2 @4,1 ajn8v -1 \
33k8ck 0 32dktc -ip8p4 1 gj2w74 @m,5 @i,4 @6u,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,5"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0229 : Certificate := decoded.getD 0 defaultCertificate
def half0229Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0230 : Certificate := decoded.getD 1 defaultCertificate
def half0230Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0231 : Certificate := decoded.getD 2 defaultCertificate
def half0231Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0232 : Certificate := decoded.getD 3 defaultCertificate
def half0232Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0233 : Certificate := decoded.getD 4 defaultCertificate
def half0233Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0234 : Certificate := decoded.getD 5 defaultCertificate
def half0234Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0235 : Certificate := decoded.getD 6 defaultCertificate
def half0235Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0236 : Certificate := decoded.getD 7 defaultCertificate
def half0236Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0237 : Certificate := decoded.getD 8 defaultCertificate
def half0237Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0238 : Certificate := decoded.getD 9 defaultCertificate
def half0238Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0239 : Certificate := decoded.getD 10 defaultCertificate
def half0239Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0240 : Certificate := decoded.getD 11 defaultCertificate
def half0240Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0241 : Certificate := decoded.getD 12 defaultCertificate
def half0241Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0242 : Certificate := decoded.getD 13 defaultCertificate
def half0242Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0243 : Certificate := decoded.getD 14 defaultCertificate
def half0243Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0244 : Certificate := decoded.getD 15 defaultCertificate
def half0244Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block013.half0229, GramData.Block013.half0229Geometry, half0229, half0229Plan⟩,
  ⟨GramData.Block013.half0230, GramData.Block013.half0230Geometry, half0230, half0230Plan⟩,
  ⟨GramData.Block013.half0231, GramData.Block013.half0231Geometry, half0231, half0231Plan⟩,
  ⟨GramData.Block013.half0232, GramData.Block013.half0232Geometry, half0232, half0232Plan⟩,
  ⟨GramData.Block013.half0233, GramData.Block013.half0233Geometry, half0233, half0233Plan⟩,
  ⟨GramData.Block013.half0234, GramData.Block013.half0234Geometry, half0234, half0234Plan⟩,
  ⟨GramData.Block013.half0235, GramData.Block013.half0235Geometry, half0235, half0235Plan⟩,
  ⟨GramData.Block013.half0236, GramData.Block013.half0236Geometry, half0236, half0236Plan⟩,
  ⟨GramData.Block013.half0237, GramData.Block013.half0237Geometry, half0237, half0237Plan⟩,
  ⟨GramData.Block013.half0238, GramData.Block013.half0238Geometry, half0238, half0238Plan⟩,
  ⟨GramData.Block013.half0239, GramData.Block013.half0239Geometry, half0239, half0239Plan⟩,
  ⟨GramData.Block013.half0240, GramData.Block013.half0240Geometry, half0240, half0240Plan⟩,
  ⟨GramData.Block013.half0241, GramData.Block013.half0241Geometry, half0241, half0241Plan⟩,
  ⟨GramData.Block013.half0242, GramData.Block013.half0242Geometry, half0242, half0242Plan⟩,
  ⟨GramData.Block013.half0243, GramData.Block013.half0243Geometry, half0243, half0243Plan⟩,
  ⟨GramData.Block013.half0244, GramData.Block013.half0244Geometry, half0244, half0244Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0229_checked : Entry.check
    ⟨GramData.Block013.half0229, GramData.Block013.half0229Geometry, half0229, half0229Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0229_check : check GramData.Block013.half0229 GramData.Block013.half0229Geometry half0229 = true :=
  (Bool.and_eq_true_iff.mp half0229_checked).1
theorem half0229_plan_check : HalfRowSemantics.check GramData.Block013.half0229.rows
    GramData.Block013.half0229Geometry HalfCapacityData.lines half0229Plan = true :=
  (Bool.and_eq_true_iff.mp half0229_checked).2

private theorem half0230_checked : Entry.check
    ⟨GramData.Block013.half0230, GramData.Block013.half0230Geometry, half0230, half0230Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0230_check : check GramData.Block013.half0230 GramData.Block013.half0230Geometry half0230 = true :=
  (Bool.and_eq_true_iff.mp half0230_checked).1
theorem half0230_plan_check : HalfRowSemantics.check GramData.Block013.half0230.rows
    GramData.Block013.half0230Geometry HalfCapacityData.lines half0230Plan = true :=
  (Bool.and_eq_true_iff.mp half0230_checked).2

private theorem half0231_checked : Entry.check
    ⟨GramData.Block013.half0231, GramData.Block013.half0231Geometry, half0231, half0231Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0231_check : check GramData.Block013.half0231 GramData.Block013.half0231Geometry half0231 = true :=
  (Bool.and_eq_true_iff.mp half0231_checked).1
theorem half0231_plan_check : HalfRowSemantics.check GramData.Block013.half0231.rows
    GramData.Block013.half0231Geometry HalfCapacityData.lines half0231Plan = true :=
  (Bool.and_eq_true_iff.mp half0231_checked).2

private theorem half0232_checked : Entry.check
    ⟨GramData.Block013.half0232, GramData.Block013.half0232Geometry, half0232, half0232Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0232_check : check GramData.Block013.half0232 GramData.Block013.half0232Geometry half0232 = true :=
  (Bool.and_eq_true_iff.mp half0232_checked).1
theorem half0232_plan_check : HalfRowSemantics.check GramData.Block013.half0232.rows
    GramData.Block013.half0232Geometry HalfCapacityData.lines half0232Plan = true :=
  (Bool.and_eq_true_iff.mp half0232_checked).2

private theorem half0233_checked : Entry.check
    ⟨GramData.Block013.half0233, GramData.Block013.half0233Geometry, half0233, half0233Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0233_check : check GramData.Block013.half0233 GramData.Block013.half0233Geometry half0233 = true :=
  (Bool.and_eq_true_iff.mp half0233_checked).1
theorem half0233_plan_check : HalfRowSemantics.check GramData.Block013.half0233.rows
    GramData.Block013.half0233Geometry HalfCapacityData.lines half0233Plan = true :=
  (Bool.and_eq_true_iff.mp half0233_checked).2

private theorem half0234_checked : Entry.check
    ⟨GramData.Block013.half0234, GramData.Block013.half0234Geometry, half0234, half0234Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0234_check : check GramData.Block013.half0234 GramData.Block013.half0234Geometry half0234 = true :=
  (Bool.and_eq_true_iff.mp half0234_checked).1
theorem half0234_plan_check : HalfRowSemantics.check GramData.Block013.half0234.rows
    GramData.Block013.half0234Geometry HalfCapacityData.lines half0234Plan = true :=
  (Bool.and_eq_true_iff.mp half0234_checked).2

private theorem half0235_checked : Entry.check
    ⟨GramData.Block013.half0235, GramData.Block013.half0235Geometry, half0235, half0235Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0235_check : check GramData.Block013.half0235 GramData.Block013.half0235Geometry half0235 = true :=
  (Bool.and_eq_true_iff.mp half0235_checked).1
theorem half0235_plan_check : HalfRowSemantics.check GramData.Block013.half0235.rows
    GramData.Block013.half0235Geometry HalfCapacityData.lines half0235Plan = true :=
  (Bool.and_eq_true_iff.mp half0235_checked).2

private theorem half0236_checked : Entry.check
    ⟨GramData.Block013.half0236, GramData.Block013.half0236Geometry, half0236, half0236Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0236_check : check GramData.Block013.half0236 GramData.Block013.half0236Geometry half0236 = true :=
  (Bool.and_eq_true_iff.mp half0236_checked).1
theorem half0236_plan_check : HalfRowSemantics.check GramData.Block013.half0236.rows
    GramData.Block013.half0236Geometry HalfCapacityData.lines half0236Plan = true :=
  (Bool.and_eq_true_iff.mp half0236_checked).2

private theorem half0237_checked : Entry.check
    ⟨GramData.Block013.half0237, GramData.Block013.half0237Geometry, half0237, half0237Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0237_check : check GramData.Block013.half0237 GramData.Block013.half0237Geometry half0237 = true :=
  (Bool.and_eq_true_iff.mp half0237_checked).1
theorem half0237_plan_check : HalfRowSemantics.check GramData.Block013.half0237.rows
    GramData.Block013.half0237Geometry HalfCapacityData.lines half0237Plan = true :=
  (Bool.and_eq_true_iff.mp half0237_checked).2

private theorem half0238_checked : Entry.check
    ⟨GramData.Block013.half0238, GramData.Block013.half0238Geometry, half0238, half0238Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0238_check : check GramData.Block013.half0238 GramData.Block013.half0238Geometry half0238 = true :=
  (Bool.and_eq_true_iff.mp half0238_checked).1
theorem half0238_plan_check : HalfRowSemantics.check GramData.Block013.half0238.rows
    GramData.Block013.half0238Geometry HalfCapacityData.lines half0238Plan = true :=
  (Bool.and_eq_true_iff.mp half0238_checked).2

private theorem half0239_checked : Entry.check
    ⟨GramData.Block013.half0239, GramData.Block013.half0239Geometry, half0239, half0239Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0239_check : check GramData.Block013.half0239 GramData.Block013.half0239Geometry half0239 = true :=
  (Bool.and_eq_true_iff.mp half0239_checked).1
theorem half0239_plan_check : HalfRowSemantics.check GramData.Block013.half0239.rows
    GramData.Block013.half0239Geometry HalfCapacityData.lines half0239Plan = true :=
  (Bool.and_eq_true_iff.mp half0239_checked).2

private theorem half0240_checked : Entry.check
    ⟨GramData.Block013.half0240, GramData.Block013.half0240Geometry, half0240, half0240Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0240_check : check GramData.Block013.half0240 GramData.Block013.half0240Geometry half0240 = true :=
  (Bool.and_eq_true_iff.mp half0240_checked).1
theorem half0240_plan_check : HalfRowSemantics.check GramData.Block013.half0240.rows
    GramData.Block013.half0240Geometry HalfCapacityData.lines half0240Plan = true :=
  (Bool.and_eq_true_iff.mp half0240_checked).2

private theorem half0241_checked : Entry.check
    ⟨GramData.Block013.half0241, GramData.Block013.half0241Geometry, half0241, half0241Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0241_check : check GramData.Block013.half0241 GramData.Block013.half0241Geometry half0241 = true :=
  (Bool.and_eq_true_iff.mp half0241_checked).1
theorem half0241_plan_check : HalfRowSemantics.check GramData.Block013.half0241.rows
    GramData.Block013.half0241Geometry HalfCapacityData.lines half0241Plan = true :=
  (Bool.and_eq_true_iff.mp half0241_checked).2

private theorem half0242_checked : Entry.check
    ⟨GramData.Block013.half0242, GramData.Block013.half0242Geometry, half0242, half0242Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0242_check : check GramData.Block013.half0242 GramData.Block013.half0242Geometry half0242 = true :=
  (Bool.and_eq_true_iff.mp half0242_checked).1
theorem half0242_plan_check : HalfRowSemantics.check GramData.Block013.half0242.rows
    GramData.Block013.half0242Geometry HalfCapacityData.lines half0242Plan = true :=
  (Bool.and_eq_true_iff.mp half0242_checked).2

private theorem half0243_checked : Entry.check
    ⟨GramData.Block013.half0243, GramData.Block013.half0243Geometry, half0243, half0243Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0243_check : check GramData.Block013.half0243 GramData.Block013.half0243Geometry half0243 = true :=
  (Bool.and_eq_true_iff.mp half0243_checked).1
theorem half0243_plan_check : HalfRowSemantics.check GramData.Block013.half0243.rows
    GramData.Block013.half0243Geometry HalfCapacityData.lines half0243Plan = true :=
  (Bool.and_eq_true_iff.mp half0243_checked).2

private theorem half0244_checked : Entry.check
    ⟨GramData.Block013.half0244, GramData.Block013.half0244Geometry, half0244, half0244Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0244_check : check GramData.Block013.half0244 GramData.Block013.half0244Geometry half0244 = true :=
  (Bool.and_eq_true_iff.mp half0244_checked).1
theorem half0244_plan_check : HalfRowSemantics.check GramData.Block013.half0244.rows
    GramData.Block013.half0244Geometry HalfCapacityData.lines half0244Plan = true :=
  (Bool.and_eq_true_iff.mp half0244_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block013
