module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block029
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block029
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block029
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fvqfcm 1 -4m3qwz 1 @8,1 d3ece @4,1 1ijikh 28e194 1oku8h -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @i,3 4m3qwy @i,2 1 33k8ci \
@m,3 @4,1 @m,1 28fccz 1olpjh 11dth3 1 gi76co @m,5 @18,c @m,2 @18,8 @m,m @1u,c 32waxz 1hc1yp @1u,k @m,2 @1u,k @m,a -fdkc4m 1 6366q0 @1y,5 @4,1 i6381 @4,1 \
1h2ft3 1a52zp 24gytx 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 -6366q1 @m,3 @4,1 @m,3 -7ytnij 1 ehqak8 @m,r @1u,c 2eq0v8 1o5hae @1u,k @m,2 @1u,k @m,a @1u,c 2essxl \
2avs52 @1u,k @m,2 @1u,k @m,a"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0488 : Certificate := decoded.getD 0 defaultCertificate
def half0488Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0489 : Certificate := decoded.getD 1 defaultCertificate
def half0489Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0490 : Certificate := decoded.getD 2 defaultCertificate
def half0490Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0491 : Certificate := decoded.getD 3 defaultCertificate
def half0491Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0492 : Certificate := decoded.getD 4 defaultCertificate
def half0492Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0493 : Certificate := decoded.getD 5 defaultCertificate
def half0493Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0494 : Certificate := decoded.getD 6 defaultCertificate
def half0494Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0495 : Certificate := decoded.getD 7 defaultCertificate
def half0495Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0496 : Certificate := decoded.getD 8 defaultCertificate
def half0496Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0497 : Certificate := decoded.getD 9 defaultCertificate
def half0497Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0498 : Certificate := decoded.getD 10 defaultCertificate
def half0498Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0499 : Certificate := decoded.getD 11 defaultCertificate
def half0499Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0500 : Certificate := decoded.getD 12 defaultCertificate
def half0500Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0501 : Certificate := decoded.getD 13 defaultCertificate
def half0501Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0502 : Certificate := decoded.getD 14 defaultCertificate
def half0502Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0503 : Certificate := decoded.getD 15 defaultCertificate
def half0503Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block029.half0488, GramData.Block029.half0488Geometry, half0488, half0488Plan⟩,
  ⟨GramData.Block029.half0489, GramData.Block029.half0489Geometry, half0489, half0489Plan⟩,
  ⟨GramData.Block029.half0490, GramData.Block029.half0490Geometry, half0490, half0490Plan⟩,
  ⟨GramData.Block029.half0491, GramData.Block029.half0491Geometry, half0491, half0491Plan⟩,
  ⟨GramData.Block029.half0492, GramData.Block029.half0492Geometry, half0492, half0492Plan⟩,
  ⟨GramData.Block029.half0493, GramData.Block029.half0493Geometry, half0493, half0493Plan⟩,
  ⟨GramData.Block029.half0494, GramData.Block029.half0494Geometry, half0494, half0494Plan⟩,
  ⟨GramData.Block029.half0495, GramData.Block029.half0495Geometry, half0495, half0495Plan⟩,
  ⟨GramData.Block029.half0496, GramData.Block029.half0496Geometry, half0496, half0496Plan⟩,
  ⟨GramData.Block029.half0497, GramData.Block029.half0497Geometry, half0497, half0497Plan⟩,
  ⟨GramData.Block029.half0498, GramData.Block029.half0498Geometry, half0498, half0498Plan⟩,
  ⟨GramData.Block029.half0499, GramData.Block029.half0499Geometry, half0499, half0499Plan⟩,
  ⟨GramData.Block029.half0500, GramData.Block029.half0500Geometry, half0500, half0500Plan⟩,
  ⟨GramData.Block029.half0501, GramData.Block029.half0501Geometry, half0501, half0501Plan⟩,
  ⟨GramData.Block029.half0502, GramData.Block029.half0502Geometry, half0502, half0502Plan⟩,
  ⟨GramData.Block029.half0503, GramData.Block029.half0503Geometry, half0503, half0503Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0488_checked : Entry.check
    ⟨GramData.Block029.half0488, GramData.Block029.half0488Geometry, half0488, half0488Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0488_check : check GramData.Block029.half0488 GramData.Block029.half0488Geometry half0488 = true :=
  (Bool.and_eq_true_iff.mp half0488_checked).1
theorem half0488_plan_check : HalfRowSemantics.check GramData.Block029.half0488.rows
    GramData.Block029.half0488Geometry HalfCapacityData.lines half0488Plan = true :=
  (Bool.and_eq_true_iff.mp half0488_checked).2

private theorem half0489_checked : Entry.check
    ⟨GramData.Block029.half0489, GramData.Block029.half0489Geometry, half0489, half0489Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0489_check : check GramData.Block029.half0489 GramData.Block029.half0489Geometry half0489 = true :=
  (Bool.and_eq_true_iff.mp half0489_checked).1
theorem half0489_plan_check : HalfRowSemantics.check GramData.Block029.half0489.rows
    GramData.Block029.half0489Geometry HalfCapacityData.lines half0489Plan = true :=
  (Bool.and_eq_true_iff.mp half0489_checked).2

private theorem half0490_checked : Entry.check
    ⟨GramData.Block029.half0490, GramData.Block029.half0490Geometry, half0490, half0490Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0490_check : check GramData.Block029.half0490 GramData.Block029.half0490Geometry half0490 = true :=
  (Bool.and_eq_true_iff.mp half0490_checked).1
theorem half0490_plan_check : HalfRowSemantics.check GramData.Block029.half0490.rows
    GramData.Block029.half0490Geometry HalfCapacityData.lines half0490Plan = true :=
  (Bool.and_eq_true_iff.mp half0490_checked).2

private theorem half0491_checked : Entry.check
    ⟨GramData.Block029.half0491, GramData.Block029.half0491Geometry, half0491, half0491Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0491_check : check GramData.Block029.half0491 GramData.Block029.half0491Geometry half0491 = true :=
  (Bool.and_eq_true_iff.mp half0491_checked).1
theorem half0491_plan_check : HalfRowSemantics.check GramData.Block029.half0491.rows
    GramData.Block029.half0491Geometry HalfCapacityData.lines half0491Plan = true :=
  (Bool.and_eq_true_iff.mp half0491_checked).2

private theorem half0492_checked : Entry.check
    ⟨GramData.Block029.half0492, GramData.Block029.half0492Geometry, half0492, half0492Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0492_check : check GramData.Block029.half0492 GramData.Block029.half0492Geometry half0492 = true :=
  (Bool.and_eq_true_iff.mp half0492_checked).1
theorem half0492_plan_check : HalfRowSemantics.check GramData.Block029.half0492.rows
    GramData.Block029.half0492Geometry HalfCapacityData.lines half0492Plan = true :=
  (Bool.and_eq_true_iff.mp half0492_checked).2

private theorem half0493_checked : Entry.check
    ⟨GramData.Block029.half0493, GramData.Block029.half0493Geometry, half0493, half0493Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0493_check : check GramData.Block029.half0493 GramData.Block029.half0493Geometry half0493 = true :=
  (Bool.and_eq_true_iff.mp half0493_checked).1
theorem half0493_plan_check : HalfRowSemantics.check GramData.Block029.half0493.rows
    GramData.Block029.half0493Geometry HalfCapacityData.lines half0493Plan = true :=
  (Bool.and_eq_true_iff.mp half0493_checked).2

private theorem half0494_checked : Entry.check
    ⟨GramData.Block029.half0494, GramData.Block029.half0494Geometry, half0494, half0494Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0494_check : check GramData.Block029.half0494 GramData.Block029.half0494Geometry half0494 = true :=
  (Bool.and_eq_true_iff.mp half0494_checked).1
theorem half0494_plan_check : HalfRowSemantics.check GramData.Block029.half0494.rows
    GramData.Block029.half0494Geometry HalfCapacityData.lines half0494Plan = true :=
  (Bool.and_eq_true_iff.mp half0494_checked).2

private theorem half0495_checked : Entry.check
    ⟨GramData.Block029.half0495, GramData.Block029.half0495Geometry, half0495, half0495Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0495_check : check GramData.Block029.half0495 GramData.Block029.half0495Geometry half0495 = true :=
  (Bool.and_eq_true_iff.mp half0495_checked).1
theorem half0495_plan_check : HalfRowSemantics.check GramData.Block029.half0495.rows
    GramData.Block029.half0495Geometry HalfCapacityData.lines half0495Plan = true :=
  (Bool.and_eq_true_iff.mp half0495_checked).2

private theorem half0496_checked : Entry.check
    ⟨GramData.Block029.half0496, GramData.Block029.half0496Geometry, half0496, half0496Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0496_check : check GramData.Block029.half0496 GramData.Block029.half0496Geometry half0496 = true :=
  (Bool.and_eq_true_iff.mp half0496_checked).1
theorem half0496_plan_check : HalfRowSemantics.check GramData.Block029.half0496.rows
    GramData.Block029.half0496Geometry HalfCapacityData.lines half0496Plan = true :=
  (Bool.and_eq_true_iff.mp half0496_checked).2

private theorem half0497_checked : Entry.check
    ⟨GramData.Block029.half0497, GramData.Block029.half0497Geometry, half0497, half0497Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0497_check : check GramData.Block029.half0497 GramData.Block029.half0497Geometry half0497 = true :=
  (Bool.and_eq_true_iff.mp half0497_checked).1
theorem half0497_plan_check : HalfRowSemantics.check GramData.Block029.half0497.rows
    GramData.Block029.half0497Geometry HalfCapacityData.lines half0497Plan = true :=
  (Bool.and_eq_true_iff.mp half0497_checked).2

private theorem half0498_checked : Entry.check
    ⟨GramData.Block029.half0498, GramData.Block029.half0498Geometry, half0498, half0498Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0498_check : check GramData.Block029.half0498 GramData.Block029.half0498Geometry half0498 = true :=
  (Bool.and_eq_true_iff.mp half0498_checked).1
theorem half0498_plan_check : HalfRowSemantics.check GramData.Block029.half0498.rows
    GramData.Block029.half0498Geometry HalfCapacityData.lines half0498Plan = true :=
  (Bool.and_eq_true_iff.mp half0498_checked).2

private theorem half0499_checked : Entry.check
    ⟨GramData.Block029.half0499, GramData.Block029.half0499Geometry, half0499, half0499Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0499_check : check GramData.Block029.half0499 GramData.Block029.half0499Geometry half0499 = true :=
  (Bool.and_eq_true_iff.mp half0499_checked).1
theorem half0499_plan_check : HalfRowSemantics.check GramData.Block029.half0499.rows
    GramData.Block029.half0499Geometry HalfCapacityData.lines half0499Plan = true :=
  (Bool.and_eq_true_iff.mp half0499_checked).2

private theorem half0500_checked : Entry.check
    ⟨GramData.Block029.half0500, GramData.Block029.half0500Geometry, half0500, half0500Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0500_check : check GramData.Block029.half0500 GramData.Block029.half0500Geometry half0500 = true :=
  (Bool.and_eq_true_iff.mp half0500_checked).1
theorem half0500_plan_check : HalfRowSemantics.check GramData.Block029.half0500.rows
    GramData.Block029.half0500Geometry HalfCapacityData.lines half0500Plan = true :=
  (Bool.and_eq_true_iff.mp half0500_checked).2

private theorem half0501_checked : Entry.check
    ⟨GramData.Block029.half0501, GramData.Block029.half0501Geometry, half0501, half0501Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0501_check : check GramData.Block029.half0501 GramData.Block029.half0501Geometry half0501 = true :=
  (Bool.and_eq_true_iff.mp half0501_checked).1
theorem half0501_plan_check : HalfRowSemantics.check GramData.Block029.half0501.rows
    GramData.Block029.half0501Geometry HalfCapacityData.lines half0501Plan = true :=
  (Bool.and_eq_true_iff.mp half0501_checked).2

private theorem half0502_checked : Entry.check
    ⟨GramData.Block029.half0502, GramData.Block029.half0502Geometry, half0502, half0502Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0502_check : check GramData.Block029.half0502 GramData.Block029.half0502Geometry half0502 = true :=
  (Bool.and_eq_true_iff.mp half0502_checked).1
theorem half0502_plan_check : HalfRowSemantics.check GramData.Block029.half0502.rows
    GramData.Block029.half0502Geometry HalfCapacityData.lines half0502Plan = true :=
  (Bool.and_eq_true_iff.mp half0502_checked).2

private theorem half0503_checked : Entry.check
    ⟨GramData.Block029.half0503, GramData.Block029.half0503Geometry, half0503, half0503Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0503_check : check GramData.Block029.half0503 GramData.Block029.half0503Geometry half0503 = true :=
  (Bool.and_eq_true_iff.mp half0503_checked).1
theorem half0503_plan_check : HalfRowSemantics.check GramData.Block029.half0503.rows
    GramData.Block029.half0503Geometry HalfCapacityData.lines half0503Plan = true :=
  (Bool.and_eq_true_iff.mp half0503_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block029
