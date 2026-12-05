module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block039
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block039
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block039
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨67, "3 -c20bsk 1 bbk7xd 1 -fdkc4m 1 6366q0 @4,2 3bk0c3 @4,1 58e17e 5xbm4t 6djk2f 8f2ivb 1 e8gosr 1 -eypl0t 1 71hxej @i,3 -6366q1 1 @q,2 -bbk7xe @m,3 \
@4,1 @m,3 -9aneb6 1 dof7ge @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0648 : Certificate := decoded.getD 0 defaultCertificate
def half0648Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0649 : Certificate := decoded.getD 1 defaultCertificate
def half0649Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0650 : Certificate := decoded.getD 2 defaultCertificate
def half0650Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block039.half0648, GramData.Block039.half0648Geometry, half0648, half0648Plan⟩,
  ⟨GramData.Block039.half0649, GramData.Block039.half0649Geometry, half0649, half0649Plan⟩,
  ⟨GramData.Block039.half0650, GramData.Block039.half0650Geometry, half0650, half0650Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0648_checked : Entry.check
    ⟨GramData.Block039.half0648, GramData.Block039.half0648Geometry, half0648, half0648Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0648_check : check GramData.Block039.half0648 GramData.Block039.half0648Geometry half0648 = true :=
  (Bool.and_eq_true_iff.mp half0648_checked).1
theorem half0648_plan_check : HalfRowSemantics.check GramData.Block039.half0648.rows
    GramData.Block039.half0648Geometry HalfCapacityData.lines half0648Plan = true :=
  (Bool.and_eq_true_iff.mp half0648_checked).2

private theorem half0649_checked : Entry.check
    ⟨GramData.Block039.half0649, GramData.Block039.half0649Geometry, half0649, half0649Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0649_check : check GramData.Block039.half0649 GramData.Block039.half0649Geometry half0649 = true :=
  (Bool.and_eq_true_iff.mp half0649_checked).1
theorem half0649_plan_check : HalfRowSemantics.check GramData.Block039.half0649.rows
    GramData.Block039.half0649Geometry HalfCapacityData.lines half0649Plan = true :=
  (Bool.and_eq_true_iff.mp half0649_checked).2

private theorem half0650_checked : Entry.check
    ⟨GramData.Block039.half0650, GramData.Block039.half0650Geometry, half0650, half0650Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0650_check : check GramData.Block039.half0650 GramData.Block039.half0650Geometry half0650 = true :=
  (Bool.and_eq_true_iff.mp half0650_checked).1
theorem half0650_plan_check : HalfRowSemantics.check GramData.Block039.half0650.rows
    GramData.Block039.half0650Geometry HalfCapacityData.lines half0650Plan = true :=
  (Bool.and_eq_true_iff.mp half0650_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block039
