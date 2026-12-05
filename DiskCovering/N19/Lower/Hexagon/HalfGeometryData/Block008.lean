module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block008
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block008
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block008
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 -6366q1 1 -dyovli 1 -8v0mln 1 @8,1 1evgj5 @4,1 2rufvn 0 3uzn4e -9aneb6 1 dof7ge 1 -eypl0t 1 71hxej @i,3 8v0mlm @i,2 1 6366q0 @m,3 \
@4,1 @m,1 1lflyf 3gqnom 5lobuo 1 fk6c8w @m,5 @18,c @m,2 @18,8 @m,m @1u,c 1mxba1 3h3ml1 @1u,k @m,2 @1u,k @m,a @1u,c 3dronb 2vorv3 @1u,k @m,2 @1u,k @m,a \
-c20bsk 1 bbk7xd @1y,5 @4,1 1wojsz @4,1 2gjlbs 0 5kw4xu 8f2ivb 1 e8gosr @e,6 @14,3 @q,2 -bbk7xe @m,3 @4,1 @m,3 -bozr32 1 bozr31 @32,7 @m,k @1u,c 2f77l3 \
4cdo15 @1u,k @m,2 @1u,k @m,a"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0140 : Certificate := decoded.getD 0 defaultCertificate
def half0140Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0141 : Certificate := decoded.getD 1 defaultCertificate
def half0141Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0142 : Certificate := decoded.getD 2 defaultCertificate
def half0142Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0143 : Certificate := decoded.getD 3 defaultCertificate
def half0143Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0144 : Certificate := decoded.getD 4 defaultCertificate
def half0144Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0145 : Certificate := decoded.getD 5 defaultCertificate
def half0145Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0146 : Certificate := decoded.getD 6 defaultCertificate
def half0146Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0147 : Certificate := decoded.getD 7 defaultCertificate
def half0147Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0148 : Certificate := decoded.getD 8 defaultCertificate
def half0148Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0149 : Certificate := decoded.getD 9 defaultCertificate
def half0149Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0150 : Certificate := decoded.getD 10 defaultCertificate
def half0150Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0151 : Certificate := decoded.getD 11 defaultCertificate
def half0151Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0152 : Certificate := decoded.getD 12 defaultCertificate
def half0152Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0153 : Certificate := decoded.getD 13 defaultCertificate
def half0153Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0154 : Certificate := decoded.getD 14 defaultCertificate
def half0154Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0155 : Certificate := decoded.getD 15 defaultCertificate
def half0155Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block008.half0140, GramData.Block008.half0140Geometry, half0140, half0140Plan⟩,
  ⟨GramData.Block008.half0141, GramData.Block008.half0141Geometry, half0141, half0141Plan⟩,
  ⟨GramData.Block008.half0142, GramData.Block008.half0142Geometry, half0142, half0142Plan⟩,
  ⟨GramData.Block008.half0143, GramData.Block008.half0143Geometry, half0143, half0143Plan⟩,
  ⟨GramData.Block008.half0144, GramData.Block008.half0144Geometry, half0144, half0144Plan⟩,
  ⟨GramData.Block008.half0145, GramData.Block008.half0145Geometry, half0145, half0145Plan⟩,
  ⟨GramData.Block008.half0146, GramData.Block008.half0146Geometry, half0146, half0146Plan⟩,
  ⟨GramData.Block008.half0147, GramData.Block008.half0147Geometry, half0147, half0147Plan⟩,
  ⟨GramData.Block008.half0148, GramData.Block008.half0148Geometry, half0148, half0148Plan⟩,
  ⟨GramData.Block008.half0149, GramData.Block008.half0149Geometry, half0149, half0149Plan⟩,
  ⟨GramData.Block008.half0150, GramData.Block008.half0150Geometry, half0150, half0150Plan⟩,
  ⟨GramData.Block008.half0151, GramData.Block008.half0151Geometry, half0151, half0151Plan⟩,
  ⟨GramData.Block008.half0152, GramData.Block008.half0152Geometry, half0152, half0152Plan⟩,
  ⟨GramData.Block008.half0153, GramData.Block008.half0153Geometry, half0153, half0153Plan⟩,
  ⟨GramData.Block008.half0154, GramData.Block008.half0154Geometry, half0154, half0154Plan⟩,
  ⟨GramData.Block008.half0155, GramData.Block008.half0155Geometry, half0155, half0155Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0140_checked : Entry.check
    ⟨GramData.Block008.half0140, GramData.Block008.half0140Geometry, half0140, half0140Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0140_check : check GramData.Block008.half0140 GramData.Block008.half0140Geometry half0140 = true :=
  (Bool.and_eq_true_iff.mp half0140_checked).1
theorem half0140_plan_check : HalfRowSemantics.check GramData.Block008.half0140.rows
    GramData.Block008.half0140Geometry HalfCapacityData.lines half0140Plan = true :=
  (Bool.and_eq_true_iff.mp half0140_checked).2

private theorem half0141_checked : Entry.check
    ⟨GramData.Block008.half0141, GramData.Block008.half0141Geometry, half0141, half0141Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0141_check : check GramData.Block008.half0141 GramData.Block008.half0141Geometry half0141 = true :=
  (Bool.and_eq_true_iff.mp half0141_checked).1
theorem half0141_plan_check : HalfRowSemantics.check GramData.Block008.half0141.rows
    GramData.Block008.half0141Geometry HalfCapacityData.lines half0141Plan = true :=
  (Bool.and_eq_true_iff.mp half0141_checked).2

private theorem half0142_checked : Entry.check
    ⟨GramData.Block008.half0142, GramData.Block008.half0142Geometry, half0142, half0142Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0142_check : check GramData.Block008.half0142 GramData.Block008.half0142Geometry half0142 = true :=
  (Bool.and_eq_true_iff.mp half0142_checked).1
theorem half0142_plan_check : HalfRowSemantics.check GramData.Block008.half0142.rows
    GramData.Block008.half0142Geometry HalfCapacityData.lines half0142Plan = true :=
  (Bool.and_eq_true_iff.mp half0142_checked).2

private theorem half0143_checked : Entry.check
    ⟨GramData.Block008.half0143, GramData.Block008.half0143Geometry, half0143, half0143Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0143_check : check GramData.Block008.half0143 GramData.Block008.half0143Geometry half0143 = true :=
  (Bool.and_eq_true_iff.mp half0143_checked).1
theorem half0143_plan_check : HalfRowSemantics.check GramData.Block008.half0143.rows
    GramData.Block008.half0143Geometry HalfCapacityData.lines half0143Plan = true :=
  (Bool.and_eq_true_iff.mp half0143_checked).2

private theorem half0144_checked : Entry.check
    ⟨GramData.Block008.half0144, GramData.Block008.half0144Geometry, half0144, half0144Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0144_check : check GramData.Block008.half0144 GramData.Block008.half0144Geometry half0144 = true :=
  (Bool.and_eq_true_iff.mp half0144_checked).1
theorem half0144_plan_check : HalfRowSemantics.check GramData.Block008.half0144.rows
    GramData.Block008.half0144Geometry HalfCapacityData.lines half0144Plan = true :=
  (Bool.and_eq_true_iff.mp half0144_checked).2

private theorem half0145_checked : Entry.check
    ⟨GramData.Block008.half0145, GramData.Block008.half0145Geometry, half0145, half0145Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0145_check : check GramData.Block008.half0145 GramData.Block008.half0145Geometry half0145 = true :=
  (Bool.and_eq_true_iff.mp half0145_checked).1
theorem half0145_plan_check : HalfRowSemantics.check GramData.Block008.half0145.rows
    GramData.Block008.half0145Geometry HalfCapacityData.lines half0145Plan = true :=
  (Bool.and_eq_true_iff.mp half0145_checked).2

private theorem half0146_checked : Entry.check
    ⟨GramData.Block008.half0146, GramData.Block008.half0146Geometry, half0146, half0146Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0146_check : check GramData.Block008.half0146 GramData.Block008.half0146Geometry half0146 = true :=
  (Bool.and_eq_true_iff.mp half0146_checked).1
theorem half0146_plan_check : HalfRowSemantics.check GramData.Block008.half0146.rows
    GramData.Block008.half0146Geometry HalfCapacityData.lines half0146Plan = true :=
  (Bool.and_eq_true_iff.mp half0146_checked).2

private theorem half0147_checked : Entry.check
    ⟨GramData.Block008.half0147, GramData.Block008.half0147Geometry, half0147, half0147Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0147_check : check GramData.Block008.half0147 GramData.Block008.half0147Geometry half0147 = true :=
  (Bool.and_eq_true_iff.mp half0147_checked).1
theorem half0147_plan_check : HalfRowSemantics.check GramData.Block008.half0147.rows
    GramData.Block008.half0147Geometry HalfCapacityData.lines half0147Plan = true :=
  (Bool.and_eq_true_iff.mp half0147_checked).2

private theorem half0148_checked : Entry.check
    ⟨GramData.Block008.half0148, GramData.Block008.half0148Geometry, half0148, half0148Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0148_check : check GramData.Block008.half0148 GramData.Block008.half0148Geometry half0148 = true :=
  (Bool.and_eq_true_iff.mp half0148_checked).1
theorem half0148_plan_check : HalfRowSemantics.check GramData.Block008.half0148.rows
    GramData.Block008.half0148Geometry HalfCapacityData.lines half0148Plan = true :=
  (Bool.and_eq_true_iff.mp half0148_checked).2

private theorem half0149_checked : Entry.check
    ⟨GramData.Block008.half0149, GramData.Block008.half0149Geometry, half0149, half0149Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0149_check : check GramData.Block008.half0149 GramData.Block008.half0149Geometry half0149 = true :=
  (Bool.and_eq_true_iff.mp half0149_checked).1
theorem half0149_plan_check : HalfRowSemantics.check GramData.Block008.half0149.rows
    GramData.Block008.half0149Geometry HalfCapacityData.lines half0149Plan = true :=
  (Bool.and_eq_true_iff.mp half0149_checked).2

private theorem half0150_checked : Entry.check
    ⟨GramData.Block008.half0150, GramData.Block008.half0150Geometry, half0150, half0150Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0150_check : check GramData.Block008.half0150 GramData.Block008.half0150Geometry half0150 = true :=
  (Bool.and_eq_true_iff.mp half0150_checked).1
theorem half0150_plan_check : HalfRowSemantics.check GramData.Block008.half0150.rows
    GramData.Block008.half0150Geometry HalfCapacityData.lines half0150Plan = true :=
  (Bool.and_eq_true_iff.mp half0150_checked).2

private theorem half0151_checked : Entry.check
    ⟨GramData.Block008.half0151, GramData.Block008.half0151Geometry, half0151, half0151Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0151_check : check GramData.Block008.half0151 GramData.Block008.half0151Geometry half0151 = true :=
  (Bool.and_eq_true_iff.mp half0151_checked).1
theorem half0151_plan_check : HalfRowSemantics.check GramData.Block008.half0151.rows
    GramData.Block008.half0151Geometry HalfCapacityData.lines half0151Plan = true :=
  (Bool.and_eq_true_iff.mp half0151_checked).2

private theorem half0152_checked : Entry.check
    ⟨GramData.Block008.half0152, GramData.Block008.half0152Geometry, half0152, half0152Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0152_check : check GramData.Block008.half0152 GramData.Block008.half0152Geometry half0152 = true :=
  (Bool.and_eq_true_iff.mp half0152_checked).1
theorem half0152_plan_check : HalfRowSemantics.check GramData.Block008.half0152.rows
    GramData.Block008.half0152Geometry HalfCapacityData.lines half0152Plan = true :=
  (Bool.and_eq_true_iff.mp half0152_checked).2

private theorem half0153_checked : Entry.check
    ⟨GramData.Block008.half0153, GramData.Block008.half0153Geometry, half0153, half0153Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0153_check : check GramData.Block008.half0153 GramData.Block008.half0153Geometry half0153 = true :=
  (Bool.and_eq_true_iff.mp half0153_checked).1
theorem half0153_plan_check : HalfRowSemantics.check GramData.Block008.half0153.rows
    GramData.Block008.half0153Geometry HalfCapacityData.lines half0153Plan = true :=
  (Bool.and_eq_true_iff.mp half0153_checked).2

private theorem half0154_checked : Entry.check
    ⟨GramData.Block008.half0154, GramData.Block008.half0154Geometry, half0154, half0154Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0154_check : check GramData.Block008.half0154 GramData.Block008.half0154Geometry half0154 = true :=
  (Bool.and_eq_true_iff.mp half0154_checked).1
theorem half0154_plan_check : HalfRowSemantics.check GramData.Block008.half0154.rows
    GramData.Block008.half0154Geometry HalfCapacityData.lines half0154Plan = true :=
  (Bool.and_eq_true_iff.mp half0154_checked).2

private theorem half0155_checked : Entry.check
    ⟨GramData.Block008.half0155, GramData.Block008.half0155Geometry, half0155, half0155Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0155_check : check GramData.Block008.half0155 GramData.Block008.half0155Geometry half0155 = true :=
  (Bool.and_eq_true_iff.mp half0155_checked).1
theorem half0155_plan_check : HalfRowSemantics.check GramData.Block008.half0155.rows
    GramData.Block008.half0155Geometry HalfCapacityData.lines half0155Plan = true :=
  (Bool.and_eq_true_iff.mp half0155_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block008
