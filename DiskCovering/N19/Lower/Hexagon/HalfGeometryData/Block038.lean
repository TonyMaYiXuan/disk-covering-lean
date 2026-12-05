module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block038
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block038
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block038
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 -6366q1 1 -dyovli 1 -8v0mln 1 @8,1 1evgj5 @4,1 2rufvn 3efzfw 42vj0d -9aneb6 1 dof7ge 1 -eypl0t 1 71hxej @i,3 8v0mlm @i,2 1 6366q0 \
@m,3 @4,1 @m,1 4pol2m 41xjqb 5lobuo 1 fk6c8w @m,5 @18,c @m,2 @18,8 @m,m -c20bsk 1 bbk7xd @1y,5 @4,1 1wojsz @4,1 2gjlbs 3wf0br 5dycxd 8f2ivb 1 e8gosr @e,6 \
@14,3 @q,2 -bbk7xe @m,3 @4,1 @m,3 -bozr32 1 bozr31 @32,7 @m,m @3o,a @4a,1 43z1l0 @3o,k @m,2 @3o,k @m,a @1u,c 4p9laa 42cjin @1u,k @m,2 @1u,k @m,a @5i,1u"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0632 : Certificate := decoded.getD 0 defaultCertificate
def half0632Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0633 : Certificate := decoded.getD 1 defaultCertificate
def half0633Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0634 : Certificate := decoded.getD 2 defaultCertificate
def half0634Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0635 : Certificate := decoded.getD 3 defaultCertificate
def half0635Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0636 : Certificate := decoded.getD 4 defaultCertificate
def half0636Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0637 : Certificate := decoded.getD 5 defaultCertificate
def half0637Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0638 : Certificate := decoded.getD 6 defaultCertificate
def half0638Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0639 : Certificate := decoded.getD 7 defaultCertificate
def half0639Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0640 : Certificate := decoded.getD 8 defaultCertificate
def half0640Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0641 : Certificate := decoded.getD 9 defaultCertificate
def half0641Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0642 : Certificate := decoded.getD 10 defaultCertificate
def half0642Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0643 : Certificate := decoded.getD 11 defaultCertificate
def half0643Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0644 : Certificate := decoded.getD 12 defaultCertificate
def half0644Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0645 : Certificate := decoded.getD 13 defaultCertificate
def half0645Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0646 : Certificate := decoded.getD 14 defaultCertificate
def half0646Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0647 : Certificate := decoded.getD 15 defaultCertificate
def half0647Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block038.half0632, GramData.Block038.half0632Geometry, half0632, half0632Plan⟩,
  ⟨GramData.Block038.half0633, GramData.Block038.half0633Geometry, half0633, half0633Plan⟩,
  ⟨GramData.Block038.half0634, GramData.Block038.half0634Geometry, half0634, half0634Plan⟩,
  ⟨GramData.Block038.half0635, GramData.Block038.half0635Geometry, half0635, half0635Plan⟩,
  ⟨GramData.Block038.half0636, GramData.Block038.half0636Geometry, half0636, half0636Plan⟩,
  ⟨GramData.Block038.half0637, GramData.Block038.half0637Geometry, half0637, half0637Plan⟩,
  ⟨GramData.Block038.half0638, GramData.Block038.half0638Geometry, half0638, half0638Plan⟩,
  ⟨GramData.Block038.half0639, GramData.Block038.half0639Geometry, half0639, half0639Plan⟩,
  ⟨GramData.Block038.half0640, GramData.Block038.half0640Geometry, half0640, half0640Plan⟩,
  ⟨GramData.Block038.half0641, GramData.Block038.half0641Geometry, half0641, half0641Plan⟩,
  ⟨GramData.Block038.half0642, GramData.Block038.half0642Geometry, half0642, half0642Plan⟩,
  ⟨GramData.Block038.half0643, GramData.Block038.half0643Geometry, half0643, half0643Plan⟩,
  ⟨GramData.Block038.half0644, GramData.Block038.half0644Geometry, half0644, half0644Plan⟩,
  ⟨GramData.Block038.half0645, GramData.Block038.half0645Geometry, half0645, half0645Plan⟩,
  ⟨GramData.Block038.half0646, GramData.Block038.half0646Geometry, half0646, half0646Plan⟩,
  ⟨GramData.Block038.half0647, GramData.Block038.half0647Geometry, half0647, half0647Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0632_checked : Entry.check
    ⟨GramData.Block038.half0632, GramData.Block038.half0632Geometry, half0632, half0632Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0632_check : check GramData.Block038.half0632 GramData.Block038.half0632Geometry half0632 = true :=
  (Bool.and_eq_true_iff.mp half0632_checked).1
theorem half0632_plan_check : HalfRowSemantics.check GramData.Block038.half0632.rows
    GramData.Block038.half0632Geometry HalfCapacityData.lines half0632Plan = true :=
  (Bool.and_eq_true_iff.mp half0632_checked).2

private theorem half0633_checked : Entry.check
    ⟨GramData.Block038.half0633, GramData.Block038.half0633Geometry, half0633, half0633Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0633_check : check GramData.Block038.half0633 GramData.Block038.half0633Geometry half0633 = true :=
  (Bool.and_eq_true_iff.mp half0633_checked).1
theorem half0633_plan_check : HalfRowSemantics.check GramData.Block038.half0633.rows
    GramData.Block038.half0633Geometry HalfCapacityData.lines half0633Plan = true :=
  (Bool.and_eq_true_iff.mp half0633_checked).2

private theorem half0634_checked : Entry.check
    ⟨GramData.Block038.half0634, GramData.Block038.half0634Geometry, half0634, half0634Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0634_check : check GramData.Block038.half0634 GramData.Block038.half0634Geometry half0634 = true :=
  (Bool.and_eq_true_iff.mp half0634_checked).1
theorem half0634_plan_check : HalfRowSemantics.check GramData.Block038.half0634.rows
    GramData.Block038.half0634Geometry HalfCapacityData.lines half0634Plan = true :=
  (Bool.and_eq_true_iff.mp half0634_checked).2

private theorem half0635_checked : Entry.check
    ⟨GramData.Block038.half0635, GramData.Block038.half0635Geometry, half0635, half0635Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0635_check : check GramData.Block038.half0635 GramData.Block038.half0635Geometry half0635 = true :=
  (Bool.and_eq_true_iff.mp half0635_checked).1
theorem half0635_plan_check : HalfRowSemantics.check GramData.Block038.half0635.rows
    GramData.Block038.half0635Geometry HalfCapacityData.lines half0635Plan = true :=
  (Bool.and_eq_true_iff.mp half0635_checked).2

private theorem half0636_checked : Entry.check
    ⟨GramData.Block038.half0636, GramData.Block038.half0636Geometry, half0636, half0636Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0636_check : check GramData.Block038.half0636 GramData.Block038.half0636Geometry half0636 = true :=
  (Bool.and_eq_true_iff.mp half0636_checked).1
theorem half0636_plan_check : HalfRowSemantics.check GramData.Block038.half0636.rows
    GramData.Block038.half0636Geometry HalfCapacityData.lines half0636Plan = true :=
  (Bool.and_eq_true_iff.mp half0636_checked).2

private theorem half0637_checked : Entry.check
    ⟨GramData.Block038.half0637, GramData.Block038.half0637Geometry, half0637, half0637Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0637_check : check GramData.Block038.half0637 GramData.Block038.half0637Geometry half0637 = true :=
  (Bool.and_eq_true_iff.mp half0637_checked).1
theorem half0637_plan_check : HalfRowSemantics.check GramData.Block038.half0637.rows
    GramData.Block038.half0637Geometry HalfCapacityData.lines half0637Plan = true :=
  (Bool.and_eq_true_iff.mp half0637_checked).2

private theorem half0638_checked : Entry.check
    ⟨GramData.Block038.half0638, GramData.Block038.half0638Geometry, half0638, half0638Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0638_check : check GramData.Block038.half0638 GramData.Block038.half0638Geometry half0638 = true :=
  (Bool.and_eq_true_iff.mp half0638_checked).1
theorem half0638_plan_check : HalfRowSemantics.check GramData.Block038.half0638.rows
    GramData.Block038.half0638Geometry HalfCapacityData.lines half0638Plan = true :=
  (Bool.and_eq_true_iff.mp half0638_checked).2

private theorem half0639_checked : Entry.check
    ⟨GramData.Block038.half0639, GramData.Block038.half0639Geometry, half0639, half0639Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0639_check : check GramData.Block038.half0639 GramData.Block038.half0639Geometry half0639 = true :=
  (Bool.and_eq_true_iff.mp half0639_checked).1
theorem half0639_plan_check : HalfRowSemantics.check GramData.Block038.half0639.rows
    GramData.Block038.half0639Geometry HalfCapacityData.lines half0639Plan = true :=
  (Bool.and_eq_true_iff.mp half0639_checked).2

private theorem half0640_checked : Entry.check
    ⟨GramData.Block038.half0640, GramData.Block038.half0640Geometry, half0640, half0640Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0640_check : check GramData.Block038.half0640 GramData.Block038.half0640Geometry half0640 = true :=
  (Bool.and_eq_true_iff.mp half0640_checked).1
theorem half0640_plan_check : HalfRowSemantics.check GramData.Block038.half0640.rows
    GramData.Block038.half0640Geometry HalfCapacityData.lines half0640Plan = true :=
  (Bool.and_eq_true_iff.mp half0640_checked).2

private theorem half0641_checked : Entry.check
    ⟨GramData.Block038.half0641, GramData.Block038.half0641Geometry, half0641, half0641Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0641_check : check GramData.Block038.half0641 GramData.Block038.half0641Geometry half0641 = true :=
  (Bool.and_eq_true_iff.mp half0641_checked).1
theorem half0641_plan_check : HalfRowSemantics.check GramData.Block038.half0641.rows
    GramData.Block038.half0641Geometry HalfCapacityData.lines half0641Plan = true :=
  (Bool.and_eq_true_iff.mp half0641_checked).2

private theorem half0642_checked : Entry.check
    ⟨GramData.Block038.half0642, GramData.Block038.half0642Geometry, half0642, half0642Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0642_check : check GramData.Block038.half0642 GramData.Block038.half0642Geometry half0642 = true :=
  (Bool.and_eq_true_iff.mp half0642_checked).1
theorem half0642_plan_check : HalfRowSemantics.check GramData.Block038.half0642.rows
    GramData.Block038.half0642Geometry HalfCapacityData.lines half0642Plan = true :=
  (Bool.and_eq_true_iff.mp half0642_checked).2

private theorem half0643_checked : Entry.check
    ⟨GramData.Block038.half0643, GramData.Block038.half0643Geometry, half0643, half0643Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0643_check : check GramData.Block038.half0643 GramData.Block038.half0643Geometry half0643 = true :=
  (Bool.and_eq_true_iff.mp half0643_checked).1
theorem half0643_plan_check : HalfRowSemantics.check GramData.Block038.half0643.rows
    GramData.Block038.half0643Geometry HalfCapacityData.lines half0643Plan = true :=
  (Bool.and_eq_true_iff.mp half0643_checked).2

private theorem half0644_checked : Entry.check
    ⟨GramData.Block038.half0644, GramData.Block038.half0644Geometry, half0644, half0644Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0644_check : check GramData.Block038.half0644 GramData.Block038.half0644Geometry half0644 = true :=
  (Bool.and_eq_true_iff.mp half0644_checked).1
theorem half0644_plan_check : HalfRowSemantics.check GramData.Block038.half0644.rows
    GramData.Block038.half0644Geometry HalfCapacityData.lines half0644Plan = true :=
  (Bool.and_eq_true_iff.mp half0644_checked).2

private theorem half0645_checked : Entry.check
    ⟨GramData.Block038.half0645, GramData.Block038.half0645Geometry, half0645, half0645Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0645_check : check GramData.Block038.half0645 GramData.Block038.half0645Geometry half0645 = true :=
  (Bool.and_eq_true_iff.mp half0645_checked).1
theorem half0645_plan_check : HalfRowSemantics.check GramData.Block038.half0645.rows
    GramData.Block038.half0645Geometry HalfCapacityData.lines half0645Plan = true :=
  (Bool.and_eq_true_iff.mp half0645_checked).2

private theorem half0646_checked : Entry.check
    ⟨GramData.Block038.half0646, GramData.Block038.half0646Geometry, half0646, half0646Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0646_check : check GramData.Block038.half0646 GramData.Block038.half0646Geometry half0646 = true :=
  (Bool.and_eq_true_iff.mp half0646_checked).1
theorem half0646_plan_check : HalfRowSemantics.check GramData.Block038.half0646.rows
    GramData.Block038.half0646Geometry HalfCapacityData.lines half0646Plan = true :=
  (Bool.and_eq_true_iff.mp half0646_checked).2

private theorem half0647_checked : Entry.check
    ⟨GramData.Block038.half0647, GramData.Block038.half0647Geometry, half0647, half0647Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0647_check : check GramData.Block038.half0647 GramData.Block038.half0647Geometry half0647 = true :=
  (Bool.and_eq_true_iff.mp half0647_checked).1
theorem half0647_plan_check : HalfRowSemantics.check GramData.Block038.half0647.rows
    GramData.Block038.half0647Geometry HalfCapacityData.lines half0647Plan = true :=
  (Bool.and_eq_true_iff.mp half0647_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block038
