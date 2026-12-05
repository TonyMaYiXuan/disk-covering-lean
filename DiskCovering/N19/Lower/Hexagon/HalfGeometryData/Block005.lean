module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block005
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block005
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block005
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fdkc4m 1 -6366q1 1 @8,1 v9hke @4,1 2zlydj 0 3drond -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @i,3 6366q0 @i,2 1 33k8ci @m,3 \
@4,1 @m,1 wlqwh 3rtupq 2l4xlt 1 gc1l78 @m,5 @18,c @m,2 @18,8 @m,m -fvqfcm 1 4m3qwy @1u,6 d3ece @4,1 1ijikh x8i53 3mrd4c 11dth3 1 gi76co @18,9 @q,2 \
-4m3qwz @m,3 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 i6381 @4,1 1h2ft3 19md27 3fn884 @3o,8 @14,4 @32,4 @m,2 @4,1 @m,3 -7ytnij 1 ehqak8 @m,r @5i,c 32oa8a \
2ts84a @5i,k @m,2 @5i,k @m,a -c20bsk 1 bbk7xd @1y,5 @4,1 3bk0c3 @4,1 58e17e 0 1h282i 8f2ivb 1 e8gosr @2g,7 @14,2 @q,2 -bbk7xe @m,3 @4,1 @m,3 -9aneb6 1 \
dof7ge @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0089 : Certificate := decoded.getD 0 defaultCertificate
def half0089Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0090 : Certificate := decoded.getD 1 defaultCertificate
def half0090Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0091 : Certificate := decoded.getD 2 defaultCertificate
def half0091Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0092 : Certificate := decoded.getD 3 defaultCertificate
def half0092Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0093 : Certificate := decoded.getD 4 defaultCertificate
def half0093Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0094 : Certificate := decoded.getD 5 defaultCertificate
def half0094Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0095 : Certificate := decoded.getD 6 defaultCertificate
def half0095Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0096 : Certificate := decoded.getD 7 defaultCertificate
def half0096Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0097 : Certificate := decoded.getD 8 defaultCertificate
def half0097Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0098 : Certificate := decoded.getD 9 defaultCertificate
def half0098Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0099 : Certificate := decoded.getD 10 defaultCertificate
def half0099Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0100 : Certificate := decoded.getD 11 defaultCertificate
def half0100Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0101 : Certificate := decoded.getD 12 defaultCertificate
def half0101Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0102 : Certificate := decoded.getD 13 defaultCertificate
def half0102Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0103 : Certificate := decoded.getD 14 defaultCertificate
def half0103Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0104 : Certificate := decoded.getD 15 defaultCertificate
def half0104Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block005.half0089, GramData.Block005.half0089Geometry, half0089, half0089Plan⟩,
  ⟨GramData.Block005.half0090, GramData.Block005.half0090Geometry, half0090, half0090Plan⟩,
  ⟨GramData.Block005.half0091, GramData.Block005.half0091Geometry, half0091, half0091Plan⟩,
  ⟨GramData.Block005.half0092, GramData.Block005.half0092Geometry, half0092, half0092Plan⟩,
  ⟨GramData.Block005.half0093, GramData.Block005.half0093Geometry, half0093, half0093Plan⟩,
  ⟨GramData.Block005.half0094, GramData.Block005.half0094Geometry, half0094, half0094Plan⟩,
  ⟨GramData.Block005.half0095, GramData.Block005.half0095Geometry, half0095, half0095Plan⟩,
  ⟨GramData.Block005.half0096, GramData.Block005.half0096Geometry, half0096, half0096Plan⟩,
  ⟨GramData.Block005.half0097, GramData.Block005.half0097Geometry, half0097, half0097Plan⟩,
  ⟨GramData.Block005.half0098, GramData.Block005.half0098Geometry, half0098, half0098Plan⟩,
  ⟨GramData.Block005.half0099, GramData.Block005.half0099Geometry, half0099, half0099Plan⟩,
  ⟨GramData.Block005.half0100, GramData.Block005.half0100Geometry, half0100, half0100Plan⟩,
  ⟨GramData.Block005.half0101, GramData.Block005.half0101Geometry, half0101, half0101Plan⟩,
  ⟨GramData.Block005.half0102, GramData.Block005.half0102Geometry, half0102, half0102Plan⟩,
  ⟨GramData.Block005.half0103, GramData.Block005.half0103Geometry, half0103, half0103Plan⟩,
  ⟨GramData.Block005.half0104, GramData.Block005.half0104Geometry, half0104, half0104Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0089_checked : Entry.check
    ⟨GramData.Block005.half0089, GramData.Block005.half0089Geometry, half0089, half0089Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0089_check : check GramData.Block005.half0089 GramData.Block005.half0089Geometry half0089 = true :=
  (Bool.and_eq_true_iff.mp half0089_checked).1
theorem half0089_plan_check : HalfRowSemantics.check GramData.Block005.half0089.rows
    GramData.Block005.half0089Geometry HalfCapacityData.lines half0089Plan = true :=
  (Bool.and_eq_true_iff.mp half0089_checked).2

private theorem half0090_checked : Entry.check
    ⟨GramData.Block005.half0090, GramData.Block005.half0090Geometry, half0090, half0090Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0090_check : check GramData.Block005.half0090 GramData.Block005.half0090Geometry half0090 = true :=
  (Bool.and_eq_true_iff.mp half0090_checked).1
theorem half0090_plan_check : HalfRowSemantics.check GramData.Block005.half0090.rows
    GramData.Block005.half0090Geometry HalfCapacityData.lines half0090Plan = true :=
  (Bool.and_eq_true_iff.mp half0090_checked).2

private theorem half0091_checked : Entry.check
    ⟨GramData.Block005.half0091, GramData.Block005.half0091Geometry, half0091, half0091Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0091_check : check GramData.Block005.half0091 GramData.Block005.half0091Geometry half0091 = true :=
  (Bool.and_eq_true_iff.mp half0091_checked).1
theorem half0091_plan_check : HalfRowSemantics.check GramData.Block005.half0091.rows
    GramData.Block005.half0091Geometry HalfCapacityData.lines half0091Plan = true :=
  (Bool.and_eq_true_iff.mp half0091_checked).2

private theorem half0092_checked : Entry.check
    ⟨GramData.Block005.half0092, GramData.Block005.half0092Geometry, half0092, half0092Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0092_check : check GramData.Block005.half0092 GramData.Block005.half0092Geometry half0092 = true :=
  (Bool.and_eq_true_iff.mp half0092_checked).1
theorem half0092_plan_check : HalfRowSemantics.check GramData.Block005.half0092.rows
    GramData.Block005.half0092Geometry HalfCapacityData.lines half0092Plan = true :=
  (Bool.and_eq_true_iff.mp half0092_checked).2

private theorem half0093_checked : Entry.check
    ⟨GramData.Block005.half0093, GramData.Block005.half0093Geometry, half0093, half0093Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0093_check : check GramData.Block005.half0093 GramData.Block005.half0093Geometry half0093 = true :=
  (Bool.and_eq_true_iff.mp half0093_checked).1
theorem half0093_plan_check : HalfRowSemantics.check GramData.Block005.half0093.rows
    GramData.Block005.half0093Geometry HalfCapacityData.lines half0093Plan = true :=
  (Bool.and_eq_true_iff.mp half0093_checked).2

private theorem half0094_checked : Entry.check
    ⟨GramData.Block005.half0094, GramData.Block005.half0094Geometry, half0094, half0094Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0094_check : check GramData.Block005.half0094 GramData.Block005.half0094Geometry half0094 = true :=
  (Bool.and_eq_true_iff.mp half0094_checked).1
theorem half0094_plan_check : HalfRowSemantics.check GramData.Block005.half0094.rows
    GramData.Block005.half0094Geometry HalfCapacityData.lines half0094Plan = true :=
  (Bool.and_eq_true_iff.mp half0094_checked).2

private theorem half0095_checked : Entry.check
    ⟨GramData.Block005.half0095, GramData.Block005.half0095Geometry, half0095, half0095Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0095_check : check GramData.Block005.half0095 GramData.Block005.half0095Geometry half0095 = true :=
  (Bool.and_eq_true_iff.mp half0095_checked).1
theorem half0095_plan_check : HalfRowSemantics.check GramData.Block005.half0095.rows
    GramData.Block005.half0095Geometry HalfCapacityData.lines half0095Plan = true :=
  (Bool.and_eq_true_iff.mp half0095_checked).2

private theorem half0096_checked : Entry.check
    ⟨GramData.Block005.half0096, GramData.Block005.half0096Geometry, half0096, half0096Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0096_check : check GramData.Block005.half0096 GramData.Block005.half0096Geometry half0096 = true :=
  (Bool.and_eq_true_iff.mp half0096_checked).1
theorem half0096_plan_check : HalfRowSemantics.check GramData.Block005.half0096.rows
    GramData.Block005.half0096Geometry HalfCapacityData.lines half0096Plan = true :=
  (Bool.and_eq_true_iff.mp half0096_checked).2

private theorem half0097_checked : Entry.check
    ⟨GramData.Block005.half0097, GramData.Block005.half0097Geometry, half0097, half0097Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0097_check : check GramData.Block005.half0097 GramData.Block005.half0097Geometry half0097 = true :=
  (Bool.and_eq_true_iff.mp half0097_checked).1
theorem half0097_plan_check : HalfRowSemantics.check GramData.Block005.half0097.rows
    GramData.Block005.half0097Geometry HalfCapacityData.lines half0097Plan = true :=
  (Bool.and_eq_true_iff.mp half0097_checked).2

private theorem half0098_checked : Entry.check
    ⟨GramData.Block005.half0098, GramData.Block005.half0098Geometry, half0098, half0098Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0098_check : check GramData.Block005.half0098 GramData.Block005.half0098Geometry half0098 = true :=
  (Bool.and_eq_true_iff.mp half0098_checked).1
theorem half0098_plan_check : HalfRowSemantics.check GramData.Block005.half0098.rows
    GramData.Block005.half0098Geometry HalfCapacityData.lines half0098Plan = true :=
  (Bool.and_eq_true_iff.mp half0098_checked).2

private theorem half0099_checked : Entry.check
    ⟨GramData.Block005.half0099, GramData.Block005.half0099Geometry, half0099, half0099Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0099_check : check GramData.Block005.half0099 GramData.Block005.half0099Geometry half0099 = true :=
  (Bool.and_eq_true_iff.mp half0099_checked).1
theorem half0099_plan_check : HalfRowSemantics.check GramData.Block005.half0099.rows
    GramData.Block005.half0099Geometry HalfCapacityData.lines half0099Plan = true :=
  (Bool.and_eq_true_iff.mp half0099_checked).2

private theorem half0100_checked : Entry.check
    ⟨GramData.Block005.half0100, GramData.Block005.half0100Geometry, half0100, half0100Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0100_check : check GramData.Block005.half0100 GramData.Block005.half0100Geometry half0100 = true :=
  (Bool.and_eq_true_iff.mp half0100_checked).1
theorem half0100_plan_check : HalfRowSemantics.check GramData.Block005.half0100.rows
    GramData.Block005.half0100Geometry HalfCapacityData.lines half0100Plan = true :=
  (Bool.and_eq_true_iff.mp half0100_checked).2

private theorem half0101_checked : Entry.check
    ⟨GramData.Block005.half0101, GramData.Block005.half0101Geometry, half0101, half0101Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0101_check : check GramData.Block005.half0101 GramData.Block005.half0101Geometry half0101 = true :=
  (Bool.and_eq_true_iff.mp half0101_checked).1
theorem half0101_plan_check : HalfRowSemantics.check GramData.Block005.half0101.rows
    GramData.Block005.half0101Geometry HalfCapacityData.lines half0101Plan = true :=
  (Bool.and_eq_true_iff.mp half0101_checked).2

private theorem half0102_checked : Entry.check
    ⟨GramData.Block005.half0102, GramData.Block005.half0102Geometry, half0102, half0102Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0102_check : check GramData.Block005.half0102 GramData.Block005.half0102Geometry half0102 = true :=
  (Bool.and_eq_true_iff.mp half0102_checked).1
theorem half0102_plan_check : HalfRowSemantics.check GramData.Block005.half0102.rows
    GramData.Block005.half0102Geometry HalfCapacityData.lines half0102Plan = true :=
  (Bool.and_eq_true_iff.mp half0102_checked).2

private theorem half0103_checked : Entry.check
    ⟨GramData.Block005.half0103, GramData.Block005.half0103Geometry, half0103, half0103Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0103_check : check GramData.Block005.half0103 GramData.Block005.half0103Geometry half0103 = true :=
  (Bool.and_eq_true_iff.mp half0103_checked).1
theorem half0103_plan_check : HalfRowSemantics.check GramData.Block005.half0103.rows
    GramData.Block005.half0103Geometry HalfCapacityData.lines half0103Plan = true :=
  (Bool.and_eq_true_iff.mp half0103_checked).2

private theorem half0104_checked : Entry.check
    ⟨GramData.Block005.half0104, GramData.Block005.half0104Geometry, half0104, half0104Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0104_check : check GramData.Block005.half0104 GramData.Block005.half0104Geometry half0104 = true :=
  (Bool.and_eq_true_iff.mp half0104_checked).1
theorem half0104_plan_check : HalfRowSemantics.check GramData.Block005.half0104.rows
    GramData.Block005.half0104Geometry HalfCapacityData.lines half0104Plan = true :=
  (Bool.and_eq_true_iff.mp half0104_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block005
