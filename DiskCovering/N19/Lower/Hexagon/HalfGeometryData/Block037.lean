module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block037
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block037
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block037
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 -6366q1 1 -dyovli 1 -8v0mln 1 @8,1 1evgj5 @4,1 2rufvn 3eo2l5 2wr3sm -9aneb6 1 dof7ge 1 -eypl0t 1 71hxej @e,2 @m,l -c20bsk 1 bbk7xd \
@m,3 8v0mlm @4,2 1wojsz @4,1 2gjlbs 0 4kkzq6 8f2ivb 1 e8gosr @e,6 @14,3 @q,2 -bbk7xe @m,3 @4,1 @m,3 -bozr32 1 bozr31 @18,5 @m,m @1u,c 2geg55 39f7k0 @1u,k \
@m,2 @1u,k @m,a @1u,26 3ww3kw 2y9di9 @1u,k @m,2 @1u,k @m,c @1c,2 @82,2 6366q0 @7y,3 @4,1 @7y,1 3efzfw 42vj0d 5lobuo 1 fk6c8w @8k,h @m,2 @8k,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0616 : Certificate := decoded.getD 0 defaultCertificate
def half0616Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0617 : Certificate := decoded.getD 1 defaultCertificate
def half0617Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0618 : Certificate := decoded.getD 2 defaultCertificate
def half0618Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0619 : Certificate := decoded.getD 3 defaultCertificate
def half0619Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0620 : Certificate := decoded.getD 4 defaultCertificate
def half0620Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0621 : Certificate := decoded.getD 5 defaultCertificate
def half0621Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0622 : Certificate := decoded.getD 6 defaultCertificate
def half0622Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0623 : Certificate := decoded.getD 7 defaultCertificate
def half0623Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0624 : Certificate := decoded.getD 8 defaultCertificate
def half0624Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0625 : Certificate := decoded.getD 9 defaultCertificate
def half0625Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0626 : Certificate := decoded.getD 10 defaultCertificate
def half0626Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0627 : Certificate := decoded.getD 11 defaultCertificate
def half0627Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0628 : Certificate := decoded.getD 12 defaultCertificate
def half0628Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0629 : Certificate := decoded.getD 13 defaultCertificate
def half0629Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0630 : Certificate := decoded.getD 14 defaultCertificate
def half0630Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0631 : Certificate := decoded.getD 15 defaultCertificate
def half0631Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block037.half0616, GramData.Block037.half0616Geometry, half0616, half0616Plan⟩,
  ⟨GramData.Block037.half0617, GramData.Block037.half0617Geometry, half0617, half0617Plan⟩,
  ⟨GramData.Block037.half0618, GramData.Block037.half0618Geometry, half0618, half0618Plan⟩,
  ⟨GramData.Block037.half0619, GramData.Block037.half0619Geometry, half0619, half0619Plan⟩,
  ⟨GramData.Block037.half0620, GramData.Block037.half0620Geometry, half0620, half0620Plan⟩,
  ⟨GramData.Block037.half0621, GramData.Block037.half0621Geometry, half0621, half0621Plan⟩,
  ⟨GramData.Block037.half0622, GramData.Block037.half0622Geometry, half0622, half0622Plan⟩,
  ⟨GramData.Block037.half0623, GramData.Block037.half0623Geometry, half0623, half0623Plan⟩,
  ⟨GramData.Block037.half0624, GramData.Block037.half0624Geometry, half0624, half0624Plan⟩,
  ⟨GramData.Block037.half0625, GramData.Block037.half0625Geometry, half0625, half0625Plan⟩,
  ⟨GramData.Block037.half0626, GramData.Block037.half0626Geometry, half0626, half0626Plan⟩,
  ⟨GramData.Block037.half0627, GramData.Block037.half0627Geometry, half0627, half0627Plan⟩,
  ⟨GramData.Block037.half0628, GramData.Block037.half0628Geometry, half0628, half0628Plan⟩,
  ⟨GramData.Block037.half0629, GramData.Block037.half0629Geometry, half0629, half0629Plan⟩,
  ⟨GramData.Block037.half0630, GramData.Block037.half0630Geometry, half0630, half0630Plan⟩,
  ⟨GramData.Block037.half0631, GramData.Block037.half0631Geometry, half0631, half0631Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0616_checked : Entry.check
    ⟨GramData.Block037.half0616, GramData.Block037.half0616Geometry, half0616, half0616Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0616_check : check GramData.Block037.half0616 GramData.Block037.half0616Geometry half0616 = true :=
  (Bool.and_eq_true_iff.mp half0616_checked).1
theorem half0616_plan_check : HalfRowSemantics.check GramData.Block037.half0616.rows
    GramData.Block037.half0616Geometry HalfCapacityData.lines half0616Plan = true :=
  (Bool.and_eq_true_iff.mp half0616_checked).2

private theorem half0617_checked : Entry.check
    ⟨GramData.Block037.half0617, GramData.Block037.half0617Geometry, half0617, half0617Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0617_check : check GramData.Block037.half0617 GramData.Block037.half0617Geometry half0617 = true :=
  (Bool.and_eq_true_iff.mp half0617_checked).1
theorem half0617_plan_check : HalfRowSemantics.check GramData.Block037.half0617.rows
    GramData.Block037.half0617Geometry HalfCapacityData.lines half0617Plan = true :=
  (Bool.and_eq_true_iff.mp half0617_checked).2

private theorem half0618_checked : Entry.check
    ⟨GramData.Block037.half0618, GramData.Block037.half0618Geometry, half0618, half0618Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0618_check : check GramData.Block037.half0618 GramData.Block037.half0618Geometry half0618 = true :=
  (Bool.and_eq_true_iff.mp half0618_checked).1
theorem half0618_plan_check : HalfRowSemantics.check GramData.Block037.half0618.rows
    GramData.Block037.half0618Geometry HalfCapacityData.lines half0618Plan = true :=
  (Bool.and_eq_true_iff.mp half0618_checked).2

private theorem half0619_checked : Entry.check
    ⟨GramData.Block037.half0619, GramData.Block037.half0619Geometry, half0619, half0619Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0619_check : check GramData.Block037.half0619 GramData.Block037.half0619Geometry half0619 = true :=
  (Bool.and_eq_true_iff.mp half0619_checked).1
theorem half0619_plan_check : HalfRowSemantics.check GramData.Block037.half0619.rows
    GramData.Block037.half0619Geometry HalfCapacityData.lines half0619Plan = true :=
  (Bool.and_eq_true_iff.mp half0619_checked).2

private theorem half0620_checked : Entry.check
    ⟨GramData.Block037.half0620, GramData.Block037.half0620Geometry, half0620, half0620Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0620_check : check GramData.Block037.half0620 GramData.Block037.half0620Geometry half0620 = true :=
  (Bool.and_eq_true_iff.mp half0620_checked).1
theorem half0620_plan_check : HalfRowSemantics.check GramData.Block037.half0620.rows
    GramData.Block037.half0620Geometry HalfCapacityData.lines half0620Plan = true :=
  (Bool.and_eq_true_iff.mp half0620_checked).2

private theorem half0621_checked : Entry.check
    ⟨GramData.Block037.half0621, GramData.Block037.half0621Geometry, half0621, half0621Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0621_check : check GramData.Block037.half0621 GramData.Block037.half0621Geometry half0621 = true :=
  (Bool.and_eq_true_iff.mp half0621_checked).1
theorem half0621_plan_check : HalfRowSemantics.check GramData.Block037.half0621.rows
    GramData.Block037.half0621Geometry HalfCapacityData.lines half0621Plan = true :=
  (Bool.and_eq_true_iff.mp half0621_checked).2

private theorem half0622_checked : Entry.check
    ⟨GramData.Block037.half0622, GramData.Block037.half0622Geometry, half0622, half0622Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0622_check : check GramData.Block037.half0622 GramData.Block037.half0622Geometry half0622 = true :=
  (Bool.and_eq_true_iff.mp half0622_checked).1
theorem half0622_plan_check : HalfRowSemantics.check GramData.Block037.half0622.rows
    GramData.Block037.half0622Geometry HalfCapacityData.lines half0622Plan = true :=
  (Bool.and_eq_true_iff.mp half0622_checked).2

private theorem half0623_checked : Entry.check
    ⟨GramData.Block037.half0623, GramData.Block037.half0623Geometry, half0623, half0623Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0623_check : check GramData.Block037.half0623 GramData.Block037.half0623Geometry half0623 = true :=
  (Bool.and_eq_true_iff.mp half0623_checked).1
theorem half0623_plan_check : HalfRowSemantics.check GramData.Block037.half0623.rows
    GramData.Block037.half0623Geometry HalfCapacityData.lines half0623Plan = true :=
  (Bool.and_eq_true_iff.mp half0623_checked).2

private theorem half0624_checked : Entry.check
    ⟨GramData.Block037.half0624, GramData.Block037.half0624Geometry, half0624, half0624Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0624_check : check GramData.Block037.half0624 GramData.Block037.half0624Geometry half0624 = true :=
  (Bool.and_eq_true_iff.mp half0624_checked).1
theorem half0624_plan_check : HalfRowSemantics.check GramData.Block037.half0624.rows
    GramData.Block037.half0624Geometry HalfCapacityData.lines half0624Plan = true :=
  (Bool.and_eq_true_iff.mp half0624_checked).2

private theorem half0625_checked : Entry.check
    ⟨GramData.Block037.half0625, GramData.Block037.half0625Geometry, half0625, half0625Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0625_check : check GramData.Block037.half0625 GramData.Block037.half0625Geometry half0625 = true :=
  (Bool.and_eq_true_iff.mp half0625_checked).1
theorem half0625_plan_check : HalfRowSemantics.check GramData.Block037.half0625.rows
    GramData.Block037.half0625Geometry HalfCapacityData.lines half0625Plan = true :=
  (Bool.and_eq_true_iff.mp half0625_checked).2

private theorem half0626_checked : Entry.check
    ⟨GramData.Block037.half0626, GramData.Block037.half0626Geometry, half0626, half0626Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0626_check : check GramData.Block037.half0626 GramData.Block037.half0626Geometry half0626 = true :=
  (Bool.and_eq_true_iff.mp half0626_checked).1
theorem half0626_plan_check : HalfRowSemantics.check GramData.Block037.half0626.rows
    GramData.Block037.half0626Geometry HalfCapacityData.lines half0626Plan = true :=
  (Bool.and_eq_true_iff.mp half0626_checked).2

private theorem half0627_checked : Entry.check
    ⟨GramData.Block037.half0627, GramData.Block037.half0627Geometry, half0627, half0627Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0627_check : check GramData.Block037.half0627 GramData.Block037.half0627Geometry half0627 = true :=
  (Bool.and_eq_true_iff.mp half0627_checked).1
theorem half0627_plan_check : HalfRowSemantics.check GramData.Block037.half0627.rows
    GramData.Block037.half0627Geometry HalfCapacityData.lines half0627Plan = true :=
  (Bool.and_eq_true_iff.mp half0627_checked).2

private theorem half0628_checked : Entry.check
    ⟨GramData.Block037.half0628, GramData.Block037.half0628Geometry, half0628, half0628Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0628_check : check GramData.Block037.half0628 GramData.Block037.half0628Geometry half0628 = true :=
  (Bool.and_eq_true_iff.mp half0628_checked).1
theorem half0628_plan_check : HalfRowSemantics.check GramData.Block037.half0628.rows
    GramData.Block037.half0628Geometry HalfCapacityData.lines half0628Plan = true :=
  (Bool.and_eq_true_iff.mp half0628_checked).2

private theorem half0629_checked : Entry.check
    ⟨GramData.Block037.half0629, GramData.Block037.half0629Geometry, half0629, half0629Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0629_check : check GramData.Block037.half0629 GramData.Block037.half0629Geometry half0629 = true :=
  (Bool.and_eq_true_iff.mp half0629_checked).1
theorem half0629_plan_check : HalfRowSemantics.check GramData.Block037.half0629.rows
    GramData.Block037.half0629Geometry HalfCapacityData.lines half0629Plan = true :=
  (Bool.and_eq_true_iff.mp half0629_checked).2

private theorem half0630_checked : Entry.check
    ⟨GramData.Block037.half0630, GramData.Block037.half0630Geometry, half0630, half0630Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0630_check : check GramData.Block037.half0630 GramData.Block037.half0630Geometry half0630 = true :=
  (Bool.and_eq_true_iff.mp half0630_checked).1
theorem half0630_plan_check : HalfRowSemantics.check GramData.Block037.half0630.rows
    GramData.Block037.half0630Geometry HalfCapacityData.lines half0630Plan = true :=
  (Bool.and_eq_true_iff.mp half0630_checked).2

private theorem half0631_checked : Entry.check
    ⟨GramData.Block037.half0631, GramData.Block037.half0631Geometry, half0631, half0631Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0631_check : check GramData.Block037.half0631 GramData.Block037.half0631Geometry half0631 = true :=
  (Bool.and_eq_true_iff.mp half0631_checked).1
theorem half0631_plan_check : HalfRowSemantics.check GramData.Block037.half0631.rows
    GramData.Block037.half0631Geometry HalfCapacityData.lines half0631Plan = true :=
  (Bool.and_eq_true_iff.mp half0631_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block037
