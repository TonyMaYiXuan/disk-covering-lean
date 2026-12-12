module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block038
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block038
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block038
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9vvJ8RxlqQG5[ZJ*dIU!w[)UX@:n^RZGO8d7O9p:0]]O3[tB!yxY#$M%Nl:X^634,jCZXN%P3$imMMqtUg,+W2Ljm3gg[]gC-S9jq6R.$0-PON!mEbj+8:!U2d4zcl;*PxflD^A3c~;YtN-_#Km^:J+].kBtAr~m.@M)32gqlJt]6Am+1fW!yhnqsgN)j:YcDIUrfIw_2os0@ggO8+0-L(NASwppM6&z3S$),&H3rh6AjJR[2yC&SL6-G+5&]hS2r~c[5&%;49ReBzf1c3t0D?r=34jWT04gK[000/b002"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0632 : Certificate := decoded.getD 0 defaultCertificate
def half0632Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0633 : Certificate := decoded.getD 1 defaultCertificate
def half0633Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0634 : Certificate := decoded.getD 2 defaultCertificate
def half0634Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0635 : Certificate := decoded.getD 3 defaultCertificate
def half0635Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0636 : Certificate := decoded.getD 4 defaultCertificate
def half0636Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0637 : Certificate := decoded.getD 5 defaultCertificate
def half0637Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0638 : Certificate := decoded.getD 6 defaultCertificate
def half0638Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0639 : Certificate := decoded.getD 7 defaultCertificate
def half0639Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0640 : Certificate := decoded.getD 8 defaultCertificate
def half0640Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0641 : Certificate := decoded.getD 9 defaultCertificate
def half0641Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0642 : Certificate := decoded.getD 10 defaultCertificate
def half0642Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0643 : Certificate := decoded.getD 11 defaultCertificate
def half0643Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0644 : Certificate := decoded.getD 12 defaultCertificate
def half0644Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0645 : Certificate := decoded.getD 13 defaultCertificate
def half0645Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0646 : Certificate := decoded.getD 14 defaultCertificate
def half0646Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0647 : Certificate := decoded.getD 15 defaultCertificate
def half0647Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block038.half0632, GramData.Hexagon.Block038.half0632Geometry, half0632, half0632Plan⟩,
  ⟨GramData.Hexagon.Block038.half0633, GramData.Hexagon.Block038.half0633Geometry, half0633, half0633Plan⟩,
  ⟨GramData.Hexagon.Block038.half0634, GramData.Hexagon.Block038.half0634Geometry, half0634, half0634Plan⟩,
  ⟨GramData.Hexagon.Block038.half0635, GramData.Hexagon.Block038.half0635Geometry, half0635, half0635Plan⟩,
  ⟨GramData.Hexagon.Block038.half0636, GramData.Hexagon.Block038.half0636Geometry, half0636, half0636Plan⟩,
  ⟨GramData.Hexagon.Block038.half0637, GramData.Hexagon.Block038.half0637Geometry, half0637, half0637Plan⟩,
  ⟨GramData.Hexagon.Block038.half0638, GramData.Hexagon.Block038.half0638Geometry, half0638, half0638Plan⟩,
  ⟨GramData.Hexagon.Block038.half0639, GramData.Hexagon.Block038.half0639Geometry, half0639, half0639Plan⟩,
  ⟨GramData.Hexagon.Block038.half0640, GramData.Hexagon.Block038.half0640Geometry, half0640, half0640Plan⟩,
  ⟨GramData.Hexagon.Block038.half0641, GramData.Hexagon.Block038.half0641Geometry, half0641, half0641Plan⟩,
  ⟨GramData.Hexagon.Block038.half0642, GramData.Hexagon.Block038.half0642Geometry, half0642, half0642Plan⟩,
  ⟨GramData.Hexagon.Block038.half0643, GramData.Hexagon.Block038.half0643Geometry, half0643, half0643Plan⟩,
  ⟨GramData.Hexagon.Block038.half0644, GramData.Hexagon.Block038.half0644Geometry, half0644, half0644Plan⟩,
  ⟨GramData.Hexagon.Block038.half0645, GramData.Hexagon.Block038.half0645Geometry, half0645, half0645Plan⟩,
  ⟨GramData.Hexagon.Block038.half0646, GramData.Hexagon.Block038.half0646Geometry, half0646, half0646Plan⟩,
  ⟨GramData.Hexagon.Block038.half0647, GramData.Hexagon.Block038.half0647Geometry, half0647, half0647Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0632_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0632, GramData.Hexagon.Block038.half0632Geometry, half0632, half0632Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0632_check : check GramData.Hexagon.Block038.half0632 GramData.Hexagon.Block038.half0632Geometry half0632 = true :=
  (Bool.and_eq_true_iff.mp half0632_checked).1
theorem half0632_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0632.rows
    GramData.Hexagon.Block038.half0632Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0632Plan = true :=
  (Bool.and_eq_true_iff.mp half0632_checked).2

private theorem half0633_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0633, GramData.Hexagon.Block038.half0633Geometry, half0633, half0633Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0633_check : check GramData.Hexagon.Block038.half0633 GramData.Hexagon.Block038.half0633Geometry half0633 = true :=
  (Bool.and_eq_true_iff.mp half0633_checked).1
theorem half0633_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0633.rows
    GramData.Hexagon.Block038.half0633Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0633Plan = true :=
  (Bool.and_eq_true_iff.mp half0633_checked).2

private theorem half0634_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0634, GramData.Hexagon.Block038.half0634Geometry, half0634, half0634Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0634_check : check GramData.Hexagon.Block038.half0634 GramData.Hexagon.Block038.half0634Geometry half0634 = true :=
  (Bool.and_eq_true_iff.mp half0634_checked).1
theorem half0634_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0634.rows
    GramData.Hexagon.Block038.half0634Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0634Plan = true :=
  (Bool.and_eq_true_iff.mp half0634_checked).2

private theorem half0635_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0635, GramData.Hexagon.Block038.half0635Geometry, half0635, half0635Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0635_check : check GramData.Hexagon.Block038.half0635 GramData.Hexagon.Block038.half0635Geometry half0635 = true :=
  (Bool.and_eq_true_iff.mp half0635_checked).1
theorem half0635_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0635.rows
    GramData.Hexagon.Block038.half0635Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0635Plan = true :=
  (Bool.and_eq_true_iff.mp half0635_checked).2

private theorem half0636_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0636, GramData.Hexagon.Block038.half0636Geometry, half0636, half0636Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0636_check : check GramData.Hexagon.Block038.half0636 GramData.Hexagon.Block038.half0636Geometry half0636 = true :=
  (Bool.and_eq_true_iff.mp half0636_checked).1
theorem half0636_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0636.rows
    GramData.Hexagon.Block038.half0636Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0636Plan = true :=
  (Bool.and_eq_true_iff.mp half0636_checked).2

private theorem half0637_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0637, GramData.Hexagon.Block038.half0637Geometry, half0637, half0637Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0637_check : check GramData.Hexagon.Block038.half0637 GramData.Hexagon.Block038.half0637Geometry half0637 = true :=
  (Bool.and_eq_true_iff.mp half0637_checked).1
theorem half0637_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0637.rows
    GramData.Hexagon.Block038.half0637Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0637Plan = true :=
  (Bool.and_eq_true_iff.mp half0637_checked).2

private theorem half0638_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0638, GramData.Hexagon.Block038.half0638Geometry, half0638, half0638Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0638_check : check GramData.Hexagon.Block038.half0638 GramData.Hexagon.Block038.half0638Geometry half0638 = true :=
  (Bool.and_eq_true_iff.mp half0638_checked).1
theorem half0638_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0638.rows
    GramData.Hexagon.Block038.half0638Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0638Plan = true :=
  (Bool.and_eq_true_iff.mp half0638_checked).2

private theorem half0639_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0639, GramData.Hexagon.Block038.half0639Geometry, half0639, half0639Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0639_check : check GramData.Hexagon.Block038.half0639 GramData.Hexagon.Block038.half0639Geometry half0639 = true :=
  (Bool.and_eq_true_iff.mp half0639_checked).1
theorem half0639_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0639.rows
    GramData.Hexagon.Block038.half0639Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0639Plan = true :=
  (Bool.and_eq_true_iff.mp half0639_checked).2

private theorem half0640_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0640, GramData.Hexagon.Block038.half0640Geometry, half0640, half0640Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0640_check : check GramData.Hexagon.Block038.half0640 GramData.Hexagon.Block038.half0640Geometry half0640 = true :=
  (Bool.and_eq_true_iff.mp half0640_checked).1
theorem half0640_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0640.rows
    GramData.Hexagon.Block038.half0640Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0640Plan = true :=
  (Bool.and_eq_true_iff.mp half0640_checked).2

private theorem half0641_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0641, GramData.Hexagon.Block038.half0641Geometry, half0641, half0641Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0641_check : check GramData.Hexagon.Block038.half0641 GramData.Hexagon.Block038.half0641Geometry half0641 = true :=
  (Bool.and_eq_true_iff.mp half0641_checked).1
theorem half0641_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0641.rows
    GramData.Hexagon.Block038.half0641Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0641Plan = true :=
  (Bool.and_eq_true_iff.mp half0641_checked).2

private theorem half0642_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0642, GramData.Hexagon.Block038.half0642Geometry, half0642, half0642Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0642_check : check GramData.Hexagon.Block038.half0642 GramData.Hexagon.Block038.half0642Geometry half0642 = true :=
  (Bool.and_eq_true_iff.mp half0642_checked).1
theorem half0642_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0642.rows
    GramData.Hexagon.Block038.half0642Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0642Plan = true :=
  (Bool.and_eq_true_iff.mp half0642_checked).2

private theorem half0643_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0643, GramData.Hexagon.Block038.half0643Geometry, half0643, half0643Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0643_check : check GramData.Hexagon.Block038.half0643 GramData.Hexagon.Block038.half0643Geometry half0643 = true :=
  (Bool.and_eq_true_iff.mp half0643_checked).1
theorem half0643_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0643.rows
    GramData.Hexagon.Block038.half0643Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0643Plan = true :=
  (Bool.and_eq_true_iff.mp half0643_checked).2

private theorem half0644_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0644, GramData.Hexagon.Block038.half0644Geometry, half0644, half0644Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0644_check : check GramData.Hexagon.Block038.half0644 GramData.Hexagon.Block038.half0644Geometry half0644 = true :=
  (Bool.and_eq_true_iff.mp half0644_checked).1
theorem half0644_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0644.rows
    GramData.Hexagon.Block038.half0644Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0644Plan = true :=
  (Bool.and_eq_true_iff.mp half0644_checked).2

private theorem half0645_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0645, GramData.Hexagon.Block038.half0645Geometry, half0645, half0645Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0645_check : check GramData.Hexagon.Block038.half0645 GramData.Hexagon.Block038.half0645Geometry half0645 = true :=
  (Bool.and_eq_true_iff.mp half0645_checked).1
theorem half0645_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0645.rows
    GramData.Hexagon.Block038.half0645Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0645Plan = true :=
  (Bool.and_eq_true_iff.mp half0645_checked).2

private theorem half0646_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0646, GramData.Hexagon.Block038.half0646Geometry, half0646, half0646Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0646_check : check GramData.Hexagon.Block038.half0646 GramData.Hexagon.Block038.half0646Geometry half0646 = true :=
  (Bool.and_eq_true_iff.mp half0646_checked).1
theorem half0646_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0646.rows
    GramData.Hexagon.Block038.half0646Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0646Plan = true :=
  (Bool.and_eq_true_iff.mp half0646_checked).2

private theorem half0647_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block038.half0647, GramData.Hexagon.Block038.half0647Geometry, half0647, half0647Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0647_check : check GramData.Hexagon.Block038.half0647 GramData.Hexagon.Block038.half0647Geometry half0647 = true :=
  (Bool.and_eq_true_iff.mp half0647_checked).1
theorem half0647_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block038.half0647.rows
    GramData.Hexagon.Block038.half0647Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0647Plan = true :=
  (Bool.and_eq_true_iff.mp half0647_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block038
