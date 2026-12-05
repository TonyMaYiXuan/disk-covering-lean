module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block031
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block031
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block031
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fvqfcm 1 -4m3qwz 1 @8,1 d3ece @4,1 1ijikh 32waxz 1hc1yp -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @e,2 @m,l -fdkc4m 1 6366q0 \
@m,3 4m3qwy @4,2 i6381 @4,1 1h2ft3 1a52zp 24gytx 2l4xlt 1 gc1l78 @m,5 @14,4 @q,2 -6366q1 @m,3 @4,1 @m,3 -7ytnij 1 ehqak8 @m,r @1u,c 2essxl 1o6iiz @1u,k \
@m,2 @1u,k @m,a @1u,c 2eq0v8 2ayk7f @1u,k @m,2 @1u,k @m,c @1q,2 @68,2 33k8ci @64,3 @4,1 @64,1 32wu6i 2pgiv1 11dth3 1 gi76co @6q,h @m,2 @7c,k @m,a @3o,c \
37wjsq 2pf2c5 @3o,k @m,2 @32,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0520 : Certificate := decoded.getD 0 defaultCertificate
def half0520Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0521 : Certificate := decoded.getD 1 defaultCertificate
def half0521Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0522 : Certificate := decoded.getD 2 defaultCertificate
def half0522Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0523 : Certificate := decoded.getD 3 defaultCertificate
def half0523Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0524 : Certificate := decoded.getD 4 defaultCertificate
def half0524Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0525 : Certificate := decoded.getD 5 defaultCertificate
def half0525Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0526 : Certificate := decoded.getD 6 defaultCertificate
def half0526Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0527 : Certificate := decoded.getD 7 defaultCertificate
def half0527Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0528 : Certificate := decoded.getD 8 defaultCertificate
def half0528Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0529 : Certificate := decoded.getD 9 defaultCertificate
def half0529Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0530 : Certificate := decoded.getD 10 defaultCertificate
def half0530Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0531 : Certificate := decoded.getD 11 defaultCertificate
def half0531Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0532 : Certificate := decoded.getD 12 defaultCertificate
def half0532Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0533 : Certificate := decoded.getD 13 defaultCertificate
def half0533Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0534 : Certificate := decoded.getD 14 defaultCertificate
def half0534Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0535 : Certificate := decoded.getD 15 defaultCertificate
def half0535Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block031.half0520, GramData.Block031.half0520Geometry, half0520, half0520Plan⟩,
  ⟨GramData.Block031.half0521, GramData.Block031.half0521Geometry, half0521, half0521Plan⟩,
  ⟨GramData.Block031.half0522, GramData.Block031.half0522Geometry, half0522, half0522Plan⟩,
  ⟨GramData.Block031.half0523, GramData.Block031.half0523Geometry, half0523, half0523Plan⟩,
  ⟨GramData.Block031.half0524, GramData.Block031.half0524Geometry, half0524, half0524Plan⟩,
  ⟨GramData.Block031.half0525, GramData.Block031.half0525Geometry, half0525, half0525Plan⟩,
  ⟨GramData.Block031.half0526, GramData.Block031.half0526Geometry, half0526, half0526Plan⟩,
  ⟨GramData.Block031.half0527, GramData.Block031.half0527Geometry, half0527, half0527Plan⟩,
  ⟨GramData.Block031.half0528, GramData.Block031.half0528Geometry, half0528, half0528Plan⟩,
  ⟨GramData.Block031.half0529, GramData.Block031.half0529Geometry, half0529, half0529Plan⟩,
  ⟨GramData.Block031.half0530, GramData.Block031.half0530Geometry, half0530, half0530Plan⟩,
  ⟨GramData.Block031.half0531, GramData.Block031.half0531Geometry, half0531, half0531Plan⟩,
  ⟨GramData.Block031.half0532, GramData.Block031.half0532Geometry, half0532, half0532Plan⟩,
  ⟨GramData.Block031.half0533, GramData.Block031.half0533Geometry, half0533, half0533Plan⟩,
  ⟨GramData.Block031.half0534, GramData.Block031.half0534Geometry, half0534, half0534Plan⟩,
  ⟨GramData.Block031.half0535, GramData.Block031.half0535Geometry, half0535, half0535Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0520_checked : Entry.check
    ⟨GramData.Block031.half0520, GramData.Block031.half0520Geometry, half0520, half0520Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0520_check : check GramData.Block031.half0520 GramData.Block031.half0520Geometry half0520 = true :=
  (Bool.and_eq_true_iff.mp half0520_checked).1
theorem half0520_plan_check : HalfRowSemantics.check GramData.Block031.half0520.rows
    GramData.Block031.half0520Geometry HalfCapacityData.lines half0520Plan = true :=
  (Bool.and_eq_true_iff.mp half0520_checked).2

private theorem half0521_checked : Entry.check
    ⟨GramData.Block031.half0521, GramData.Block031.half0521Geometry, half0521, half0521Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0521_check : check GramData.Block031.half0521 GramData.Block031.half0521Geometry half0521 = true :=
  (Bool.and_eq_true_iff.mp half0521_checked).1
theorem half0521_plan_check : HalfRowSemantics.check GramData.Block031.half0521.rows
    GramData.Block031.half0521Geometry HalfCapacityData.lines half0521Plan = true :=
  (Bool.and_eq_true_iff.mp half0521_checked).2

private theorem half0522_checked : Entry.check
    ⟨GramData.Block031.half0522, GramData.Block031.half0522Geometry, half0522, half0522Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0522_check : check GramData.Block031.half0522 GramData.Block031.half0522Geometry half0522 = true :=
  (Bool.and_eq_true_iff.mp half0522_checked).1
theorem half0522_plan_check : HalfRowSemantics.check GramData.Block031.half0522.rows
    GramData.Block031.half0522Geometry HalfCapacityData.lines half0522Plan = true :=
  (Bool.and_eq_true_iff.mp half0522_checked).2

private theorem half0523_checked : Entry.check
    ⟨GramData.Block031.half0523, GramData.Block031.half0523Geometry, half0523, half0523Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0523_check : check GramData.Block031.half0523 GramData.Block031.half0523Geometry half0523 = true :=
  (Bool.and_eq_true_iff.mp half0523_checked).1
theorem half0523_plan_check : HalfRowSemantics.check GramData.Block031.half0523.rows
    GramData.Block031.half0523Geometry HalfCapacityData.lines half0523Plan = true :=
  (Bool.and_eq_true_iff.mp half0523_checked).2

private theorem half0524_checked : Entry.check
    ⟨GramData.Block031.half0524, GramData.Block031.half0524Geometry, half0524, half0524Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0524_check : check GramData.Block031.half0524 GramData.Block031.half0524Geometry half0524 = true :=
  (Bool.and_eq_true_iff.mp half0524_checked).1
theorem half0524_plan_check : HalfRowSemantics.check GramData.Block031.half0524.rows
    GramData.Block031.half0524Geometry HalfCapacityData.lines half0524Plan = true :=
  (Bool.and_eq_true_iff.mp half0524_checked).2

private theorem half0525_checked : Entry.check
    ⟨GramData.Block031.half0525, GramData.Block031.half0525Geometry, half0525, half0525Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0525_check : check GramData.Block031.half0525 GramData.Block031.half0525Geometry half0525 = true :=
  (Bool.and_eq_true_iff.mp half0525_checked).1
theorem half0525_plan_check : HalfRowSemantics.check GramData.Block031.half0525.rows
    GramData.Block031.half0525Geometry HalfCapacityData.lines half0525Plan = true :=
  (Bool.and_eq_true_iff.mp half0525_checked).2

private theorem half0526_checked : Entry.check
    ⟨GramData.Block031.half0526, GramData.Block031.half0526Geometry, half0526, half0526Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0526_check : check GramData.Block031.half0526 GramData.Block031.half0526Geometry half0526 = true :=
  (Bool.and_eq_true_iff.mp half0526_checked).1
theorem half0526_plan_check : HalfRowSemantics.check GramData.Block031.half0526.rows
    GramData.Block031.half0526Geometry HalfCapacityData.lines half0526Plan = true :=
  (Bool.and_eq_true_iff.mp half0526_checked).2

private theorem half0527_checked : Entry.check
    ⟨GramData.Block031.half0527, GramData.Block031.half0527Geometry, half0527, half0527Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0527_check : check GramData.Block031.half0527 GramData.Block031.half0527Geometry half0527 = true :=
  (Bool.and_eq_true_iff.mp half0527_checked).1
theorem half0527_plan_check : HalfRowSemantics.check GramData.Block031.half0527.rows
    GramData.Block031.half0527Geometry HalfCapacityData.lines half0527Plan = true :=
  (Bool.and_eq_true_iff.mp half0527_checked).2

private theorem half0528_checked : Entry.check
    ⟨GramData.Block031.half0528, GramData.Block031.half0528Geometry, half0528, half0528Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0528_check : check GramData.Block031.half0528 GramData.Block031.half0528Geometry half0528 = true :=
  (Bool.and_eq_true_iff.mp half0528_checked).1
theorem half0528_plan_check : HalfRowSemantics.check GramData.Block031.half0528.rows
    GramData.Block031.half0528Geometry HalfCapacityData.lines half0528Plan = true :=
  (Bool.and_eq_true_iff.mp half0528_checked).2

private theorem half0529_checked : Entry.check
    ⟨GramData.Block031.half0529, GramData.Block031.half0529Geometry, half0529, half0529Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0529_check : check GramData.Block031.half0529 GramData.Block031.half0529Geometry half0529 = true :=
  (Bool.and_eq_true_iff.mp half0529_checked).1
theorem half0529_plan_check : HalfRowSemantics.check GramData.Block031.half0529.rows
    GramData.Block031.half0529Geometry HalfCapacityData.lines half0529Plan = true :=
  (Bool.and_eq_true_iff.mp half0529_checked).2

private theorem half0530_checked : Entry.check
    ⟨GramData.Block031.half0530, GramData.Block031.half0530Geometry, half0530, half0530Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0530_check : check GramData.Block031.half0530 GramData.Block031.half0530Geometry half0530 = true :=
  (Bool.and_eq_true_iff.mp half0530_checked).1
theorem half0530_plan_check : HalfRowSemantics.check GramData.Block031.half0530.rows
    GramData.Block031.half0530Geometry HalfCapacityData.lines half0530Plan = true :=
  (Bool.and_eq_true_iff.mp half0530_checked).2

private theorem half0531_checked : Entry.check
    ⟨GramData.Block031.half0531, GramData.Block031.half0531Geometry, half0531, half0531Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0531_check : check GramData.Block031.half0531 GramData.Block031.half0531Geometry half0531 = true :=
  (Bool.and_eq_true_iff.mp half0531_checked).1
theorem half0531_plan_check : HalfRowSemantics.check GramData.Block031.half0531.rows
    GramData.Block031.half0531Geometry HalfCapacityData.lines half0531Plan = true :=
  (Bool.and_eq_true_iff.mp half0531_checked).2

private theorem half0532_checked : Entry.check
    ⟨GramData.Block031.half0532, GramData.Block031.half0532Geometry, half0532, half0532Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0532_check : check GramData.Block031.half0532 GramData.Block031.half0532Geometry half0532 = true :=
  (Bool.and_eq_true_iff.mp half0532_checked).1
theorem half0532_plan_check : HalfRowSemantics.check GramData.Block031.half0532.rows
    GramData.Block031.half0532Geometry HalfCapacityData.lines half0532Plan = true :=
  (Bool.and_eq_true_iff.mp half0532_checked).2

private theorem half0533_checked : Entry.check
    ⟨GramData.Block031.half0533, GramData.Block031.half0533Geometry, half0533, half0533Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0533_check : check GramData.Block031.half0533 GramData.Block031.half0533Geometry half0533 = true :=
  (Bool.and_eq_true_iff.mp half0533_checked).1
theorem half0533_plan_check : HalfRowSemantics.check GramData.Block031.half0533.rows
    GramData.Block031.half0533Geometry HalfCapacityData.lines half0533Plan = true :=
  (Bool.and_eq_true_iff.mp half0533_checked).2

private theorem half0534_checked : Entry.check
    ⟨GramData.Block031.half0534, GramData.Block031.half0534Geometry, half0534, half0534Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0534_check : check GramData.Block031.half0534 GramData.Block031.half0534Geometry half0534 = true :=
  (Bool.and_eq_true_iff.mp half0534_checked).1
theorem half0534_plan_check : HalfRowSemantics.check GramData.Block031.half0534.rows
    GramData.Block031.half0534Geometry HalfCapacityData.lines half0534Plan = true :=
  (Bool.and_eq_true_iff.mp half0534_checked).2

private theorem half0535_checked : Entry.check
    ⟨GramData.Block031.half0535, GramData.Block031.half0535Geometry, half0535, half0535Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0535_check : check GramData.Block031.half0535 GramData.Block031.half0535Geometry half0535 = true :=
  (Bool.and_eq_true_iff.mp half0535_checked).1
theorem half0535_plan_check : HalfRowSemantics.check GramData.Block031.half0535.rows
    GramData.Block031.half0535Geometry HalfCapacityData.lines half0535Plan = true :=
  (Bool.and_eq_true_iff.mp half0535_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block031
