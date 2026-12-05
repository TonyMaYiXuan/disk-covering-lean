module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block007
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block007
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block007
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 -6366q1 1 -eqhd19 1 -7ialb8 1 @8,1 n2z3e @4,1 1f4el8 0 3mpeo7 -9aneb6 1 dof7ge 1 -eypl0t 1 71hxej @e,2 @m,l -dyovli 1 8v0mlm @m,3 \
7ialb7 @4,2 rshfs @4,1 1cq1ag 0 3wf0bs 5lobuo 1 fk6c8w @e,6 @14,3 @q,2 -8v0mln @m,3 @4,1 @m,3 -aji7hy 1 cqqrtm @18,5 @m,m -c20bsk 1 bbk7xd @1y,5 @4,1 \
1wojsz @4,1 2gjlbs 0 39i93w 8f2ivb 1 e8gosr @e,6 @14,3 @q,2 -bbk7xe @m,3 @4,1 @m,3 -bozr32 1 bozr31 @32,7 @m,k @1u,d 3b9mrx @1u,l @m,1 @1u,l @m,9 @1u,d \
4js0lj @1u,l @m,1 @1u,l @m,b @1c,2 @82,2 6366q0 @4,2 1evgj5 @4,1 2rufvn 0 3uzn4e @7c,4 @8k,8 @1c,4 @m,2 @4,1 @m,3 @8k,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0124 : Certificate := decoded.getD 0 defaultCertificate
def half0124Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0125 : Certificate := decoded.getD 1 defaultCertificate
def half0125Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0126 : Certificate := decoded.getD 2 defaultCertificate
def half0126Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0127 : Certificate := decoded.getD 3 defaultCertificate
def half0127Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0128 : Certificate := decoded.getD 4 defaultCertificate
def half0128Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0129 : Certificate := decoded.getD 5 defaultCertificate
def half0129Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0130 : Certificate := decoded.getD 6 defaultCertificate
def half0130Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0131 : Certificate := decoded.getD 7 defaultCertificate
def half0131Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0132 : Certificate := decoded.getD 8 defaultCertificate
def half0132Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0133 : Certificate := decoded.getD 9 defaultCertificate
def half0133Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0134 : Certificate := decoded.getD 10 defaultCertificate
def half0134Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0135 : Certificate := decoded.getD 11 defaultCertificate
def half0135Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0136 : Certificate := decoded.getD 12 defaultCertificate
def half0136Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0137 : Certificate := decoded.getD 13 defaultCertificate
def half0137Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0138 : Certificate := decoded.getD 14 defaultCertificate
def half0138Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0139 : Certificate := decoded.getD 15 defaultCertificate
def half0139Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block007.half0124, GramData.Block007.half0124Geometry, half0124, half0124Plan⟩,
  ⟨GramData.Block007.half0125, GramData.Block007.half0125Geometry, half0125, half0125Plan⟩,
  ⟨GramData.Block007.half0126, GramData.Block007.half0126Geometry, half0126, half0126Plan⟩,
  ⟨GramData.Block007.half0127, GramData.Block007.half0127Geometry, half0127, half0127Plan⟩,
  ⟨GramData.Block007.half0128, GramData.Block007.half0128Geometry, half0128, half0128Plan⟩,
  ⟨GramData.Block007.half0129, GramData.Block007.half0129Geometry, half0129, half0129Plan⟩,
  ⟨GramData.Block007.half0130, GramData.Block007.half0130Geometry, half0130, half0130Plan⟩,
  ⟨GramData.Block007.half0131, GramData.Block007.half0131Geometry, half0131, half0131Plan⟩,
  ⟨GramData.Block007.half0132, GramData.Block007.half0132Geometry, half0132, half0132Plan⟩,
  ⟨GramData.Block007.half0133, GramData.Block007.half0133Geometry, half0133, half0133Plan⟩,
  ⟨GramData.Block007.half0134, GramData.Block007.half0134Geometry, half0134, half0134Plan⟩,
  ⟨GramData.Block007.half0135, GramData.Block007.half0135Geometry, half0135, half0135Plan⟩,
  ⟨GramData.Block007.half0136, GramData.Block007.half0136Geometry, half0136, half0136Plan⟩,
  ⟨GramData.Block007.half0137, GramData.Block007.half0137Geometry, half0137, half0137Plan⟩,
  ⟨GramData.Block007.half0138, GramData.Block007.half0138Geometry, half0138, half0138Plan⟩,
  ⟨GramData.Block007.half0139, GramData.Block007.half0139Geometry, half0139, half0139Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0124_checked : Entry.check
    ⟨GramData.Block007.half0124, GramData.Block007.half0124Geometry, half0124, half0124Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0124_check : check GramData.Block007.half0124 GramData.Block007.half0124Geometry half0124 = true :=
  (Bool.and_eq_true_iff.mp half0124_checked).1
theorem half0124_plan_check : HalfRowSemantics.check GramData.Block007.half0124.rows
    GramData.Block007.half0124Geometry HalfCapacityData.lines half0124Plan = true :=
  (Bool.and_eq_true_iff.mp half0124_checked).2

private theorem half0125_checked : Entry.check
    ⟨GramData.Block007.half0125, GramData.Block007.half0125Geometry, half0125, half0125Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0125_check : check GramData.Block007.half0125 GramData.Block007.half0125Geometry half0125 = true :=
  (Bool.and_eq_true_iff.mp half0125_checked).1
theorem half0125_plan_check : HalfRowSemantics.check GramData.Block007.half0125.rows
    GramData.Block007.half0125Geometry HalfCapacityData.lines half0125Plan = true :=
  (Bool.and_eq_true_iff.mp half0125_checked).2

private theorem half0126_checked : Entry.check
    ⟨GramData.Block007.half0126, GramData.Block007.half0126Geometry, half0126, half0126Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0126_check : check GramData.Block007.half0126 GramData.Block007.half0126Geometry half0126 = true :=
  (Bool.and_eq_true_iff.mp half0126_checked).1
theorem half0126_plan_check : HalfRowSemantics.check GramData.Block007.half0126.rows
    GramData.Block007.half0126Geometry HalfCapacityData.lines half0126Plan = true :=
  (Bool.and_eq_true_iff.mp half0126_checked).2

private theorem half0127_checked : Entry.check
    ⟨GramData.Block007.half0127, GramData.Block007.half0127Geometry, half0127, half0127Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0127_check : check GramData.Block007.half0127 GramData.Block007.half0127Geometry half0127 = true :=
  (Bool.and_eq_true_iff.mp half0127_checked).1
theorem half0127_plan_check : HalfRowSemantics.check GramData.Block007.half0127.rows
    GramData.Block007.half0127Geometry HalfCapacityData.lines half0127Plan = true :=
  (Bool.and_eq_true_iff.mp half0127_checked).2

private theorem half0128_checked : Entry.check
    ⟨GramData.Block007.half0128, GramData.Block007.half0128Geometry, half0128, half0128Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0128_check : check GramData.Block007.half0128 GramData.Block007.half0128Geometry half0128 = true :=
  (Bool.and_eq_true_iff.mp half0128_checked).1
theorem half0128_plan_check : HalfRowSemantics.check GramData.Block007.half0128.rows
    GramData.Block007.half0128Geometry HalfCapacityData.lines half0128Plan = true :=
  (Bool.and_eq_true_iff.mp half0128_checked).2

private theorem half0129_checked : Entry.check
    ⟨GramData.Block007.half0129, GramData.Block007.half0129Geometry, half0129, half0129Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0129_check : check GramData.Block007.half0129 GramData.Block007.half0129Geometry half0129 = true :=
  (Bool.and_eq_true_iff.mp half0129_checked).1
theorem half0129_plan_check : HalfRowSemantics.check GramData.Block007.half0129.rows
    GramData.Block007.half0129Geometry HalfCapacityData.lines half0129Plan = true :=
  (Bool.and_eq_true_iff.mp half0129_checked).2

private theorem half0130_checked : Entry.check
    ⟨GramData.Block007.half0130, GramData.Block007.half0130Geometry, half0130, half0130Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0130_check : check GramData.Block007.half0130 GramData.Block007.half0130Geometry half0130 = true :=
  (Bool.and_eq_true_iff.mp half0130_checked).1
theorem half0130_plan_check : HalfRowSemantics.check GramData.Block007.half0130.rows
    GramData.Block007.half0130Geometry HalfCapacityData.lines half0130Plan = true :=
  (Bool.and_eq_true_iff.mp half0130_checked).2

private theorem half0131_checked : Entry.check
    ⟨GramData.Block007.half0131, GramData.Block007.half0131Geometry, half0131, half0131Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0131_check : check GramData.Block007.half0131 GramData.Block007.half0131Geometry half0131 = true :=
  (Bool.and_eq_true_iff.mp half0131_checked).1
theorem half0131_plan_check : HalfRowSemantics.check GramData.Block007.half0131.rows
    GramData.Block007.half0131Geometry HalfCapacityData.lines half0131Plan = true :=
  (Bool.and_eq_true_iff.mp half0131_checked).2

private theorem half0132_checked : Entry.check
    ⟨GramData.Block007.half0132, GramData.Block007.half0132Geometry, half0132, half0132Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0132_check : check GramData.Block007.half0132 GramData.Block007.half0132Geometry half0132 = true :=
  (Bool.and_eq_true_iff.mp half0132_checked).1
theorem half0132_plan_check : HalfRowSemantics.check GramData.Block007.half0132.rows
    GramData.Block007.half0132Geometry HalfCapacityData.lines half0132Plan = true :=
  (Bool.and_eq_true_iff.mp half0132_checked).2

private theorem half0133_checked : Entry.check
    ⟨GramData.Block007.half0133, GramData.Block007.half0133Geometry, half0133, half0133Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0133_check : check GramData.Block007.half0133 GramData.Block007.half0133Geometry half0133 = true :=
  (Bool.and_eq_true_iff.mp half0133_checked).1
theorem half0133_plan_check : HalfRowSemantics.check GramData.Block007.half0133.rows
    GramData.Block007.half0133Geometry HalfCapacityData.lines half0133Plan = true :=
  (Bool.and_eq_true_iff.mp half0133_checked).2

private theorem half0134_checked : Entry.check
    ⟨GramData.Block007.half0134, GramData.Block007.half0134Geometry, half0134, half0134Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0134_check : check GramData.Block007.half0134 GramData.Block007.half0134Geometry half0134 = true :=
  (Bool.and_eq_true_iff.mp half0134_checked).1
theorem half0134_plan_check : HalfRowSemantics.check GramData.Block007.half0134.rows
    GramData.Block007.half0134Geometry HalfCapacityData.lines half0134Plan = true :=
  (Bool.and_eq_true_iff.mp half0134_checked).2

private theorem half0135_checked : Entry.check
    ⟨GramData.Block007.half0135, GramData.Block007.half0135Geometry, half0135, half0135Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0135_check : check GramData.Block007.half0135 GramData.Block007.half0135Geometry half0135 = true :=
  (Bool.and_eq_true_iff.mp half0135_checked).1
theorem half0135_plan_check : HalfRowSemantics.check GramData.Block007.half0135.rows
    GramData.Block007.half0135Geometry HalfCapacityData.lines half0135Plan = true :=
  (Bool.and_eq_true_iff.mp half0135_checked).2

private theorem half0136_checked : Entry.check
    ⟨GramData.Block007.half0136, GramData.Block007.half0136Geometry, half0136, half0136Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0136_check : check GramData.Block007.half0136 GramData.Block007.half0136Geometry half0136 = true :=
  (Bool.and_eq_true_iff.mp half0136_checked).1
theorem half0136_plan_check : HalfRowSemantics.check GramData.Block007.half0136.rows
    GramData.Block007.half0136Geometry HalfCapacityData.lines half0136Plan = true :=
  (Bool.and_eq_true_iff.mp half0136_checked).2

private theorem half0137_checked : Entry.check
    ⟨GramData.Block007.half0137, GramData.Block007.half0137Geometry, half0137, half0137Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0137_check : check GramData.Block007.half0137 GramData.Block007.half0137Geometry half0137 = true :=
  (Bool.and_eq_true_iff.mp half0137_checked).1
theorem half0137_plan_check : HalfRowSemantics.check GramData.Block007.half0137.rows
    GramData.Block007.half0137Geometry HalfCapacityData.lines half0137Plan = true :=
  (Bool.and_eq_true_iff.mp half0137_checked).2

private theorem half0138_checked : Entry.check
    ⟨GramData.Block007.half0138, GramData.Block007.half0138Geometry, half0138, half0138Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0138_check : check GramData.Block007.half0138 GramData.Block007.half0138Geometry half0138 = true :=
  (Bool.and_eq_true_iff.mp half0138_checked).1
theorem half0138_plan_check : HalfRowSemantics.check GramData.Block007.half0138.rows
    GramData.Block007.half0138Geometry HalfCapacityData.lines half0138Plan = true :=
  (Bool.and_eq_true_iff.mp half0138_checked).2

private theorem half0139_checked : Entry.check
    ⟨GramData.Block007.half0139, GramData.Block007.half0139Geometry, half0139, half0139Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0139_check : check GramData.Block007.half0139 GramData.Block007.half0139Geometry half0139 = true :=
  (Bool.and_eq_true_iff.mp half0139_checked).1
theorem half0139_plan_check : HalfRowSemantics.check GramData.Block007.half0139.rows
    GramData.Block007.half0139Geometry HalfCapacityData.lines half0139Plan = true :=
  (Bool.and_eq_true_iff.mp half0139_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block007
