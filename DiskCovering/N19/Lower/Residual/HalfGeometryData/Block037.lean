module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block037
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block037
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block037
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9vvJ8S2rIYG5[ZJuzx=XZq^m&=gj(s+WmG@EmJI%1%Lhm@1sSYaj.VijI]rE[!*x)80^h-mQcW3EK;8Pz0wt%4h6B6m-h-(+3H]lR#mx]N-6joMW]pt00w[+a33L@O1NO(;+f@d2N*pH);QazOw)K[5GN1/2y@5s1xhnlKvWIHiDmb6viqwlW(8$LAc@Dg%;Zm-3rGV,BmxQE2qpk3+yJPM34j0~4Ra7MQL9k5qCg-:0R~@KUQh~&2nh%PO8AjPHVwo@#,Hx)*2E#Q0qaCRWkU.F-8M-36EMJ3GXMoj1C"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0616 : Certificate := decoded.getD 0 defaultCertificate
def half0616Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0617 : Certificate := decoded.getD 1 defaultCertificate
def half0617Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0618 : Certificate := decoded.getD 2 defaultCertificate
def half0618Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0619 : Certificate := decoded.getD 3 defaultCertificate
def half0619Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0620 : Certificate := decoded.getD 4 defaultCertificate
def half0620Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0621 : Certificate := decoded.getD 5 defaultCertificate
def half0621Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0622 : Certificate := decoded.getD 6 defaultCertificate
def half0622Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0623 : Certificate := decoded.getD 7 defaultCertificate
def half0623Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0624 : Certificate := decoded.getD 8 defaultCertificate
def half0624Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0625 : Certificate := decoded.getD 9 defaultCertificate
def half0625Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0626 : Certificate := decoded.getD 10 defaultCertificate
def half0626Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0627 : Certificate := decoded.getD 11 defaultCertificate
def half0627Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0628 : Certificate := decoded.getD 12 defaultCertificate
def half0628Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0629 : Certificate := decoded.getD 13 defaultCertificate
def half0629Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0630 : Certificate := decoded.getD 14 defaultCertificate
def half0630Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0631 : Certificate := decoded.getD 15 defaultCertificate
def half0631Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block037.half0616, GramData.Hexagon.Block037.half0616Geometry, half0616, half0616Plan⟩,
  ⟨GramData.Hexagon.Block037.half0617, GramData.Hexagon.Block037.half0617Geometry, half0617, half0617Plan⟩,
  ⟨GramData.Hexagon.Block037.half0618, GramData.Hexagon.Block037.half0618Geometry, half0618, half0618Plan⟩,
  ⟨GramData.Hexagon.Block037.half0619, GramData.Hexagon.Block037.half0619Geometry, half0619, half0619Plan⟩,
  ⟨GramData.Hexagon.Block037.half0620, GramData.Hexagon.Block037.half0620Geometry, half0620, half0620Plan⟩,
  ⟨GramData.Hexagon.Block037.half0621, GramData.Hexagon.Block037.half0621Geometry, half0621, half0621Plan⟩,
  ⟨GramData.Hexagon.Block037.half0622, GramData.Hexagon.Block037.half0622Geometry, half0622, half0622Plan⟩,
  ⟨GramData.Hexagon.Block037.half0623, GramData.Hexagon.Block037.half0623Geometry, half0623, half0623Plan⟩,
  ⟨GramData.Hexagon.Block037.half0624, GramData.Hexagon.Block037.half0624Geometry, half0624, half0624Plan⟩,
  ⟨GramData.Hexagon.Block037.half0625, GramData.Hexagon.Block037.half0625Geometry, half0625, half0625Plan⟩,
  ⟨GramData.Hexagon.Block037.half0626, GramData.Hexagon.Block037.half0626Geometry, half0626, half0626Plan⟩,
  ⟨GramData.Hexagon.Block037.half0627, GramData.Hexagon.Block037.half0627Geometry, half0627, half0627Plan⟩,
  ⟨GramData.Hexagon.Block037.half0628, GramData.Hexagon.Block037.half0628Geometry, half0628, half0628Plan⟩,
  ⟨GramData.Hexagon.Block037.half0629, GramData.Hexagon.Block037.half0629Geometry, half0629, half0629Plan⟩,
  ⟨GramData.Hexagon.Block037.half0630, GramData.Hexagon.Block037.half0630Geometry, half0630, half0630Plan⟩,
  ⟨GramData.Hexagon.Block037.half0631, GramData.Hexagon.Block037.half0631Geometry, half0631, half0631Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0616_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0616, GramData.Hexagon.Block037.half0616Geometry, half0616, half0616Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0616_check : check GramData.Hexagon.Block037.half0616 GramData.Hexagon.Block037.half0616Geometry half0616 = true :=
  (Bool.and_eq_true_iff.mp half0616_checked).1
theorem half0616_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0616.rows
    GramData.Hexagon.Block037.half0616Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0616Plan = true :=
  (Bool.and_eq_true_iff.mp half0616_checked).2

private theorem half0617_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0617, GramData.Hexagon.Block037.half0617Geometry, half0617, half0617Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0617_check : check GramData.Hexagon.Block037.half0617 GramData.Hexagon.Block037.half0617Geometry half0617 = true :=
  (Bool.and_eq_true_iff.mp half0617_checked).1
theorem half0617_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0617.rows
    GramData.Hexagon.Block037.half0617Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0617Plan = true :=
  (Bool.and_eq_true_iff.mp half0617_checked).2

private theorem half0618_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0618, GramData.Hexagon.Block037.half0618Geometry, half0618, half0618Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0618_check : check GramData.Hexagon.Block037.half0618 GramData.Hexagon.Block037.half0618Geometry half0618 = true :=
  (Bool.and_eq_true_iff.mp half0618_checked).1
theorem half0618_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0618.rows
    GramData.Hexagon.Block037.half0618Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0618Plan = true :=
  (Bool.and_eq_true_iff.mp half0618_checked).2

private theorem half0619_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0619, GramData.Hexagon.Block037.half0619Geometry, half0619, half0619Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0619_check : check GramData.Hexagon.Block037.half0619 GramData.Hexagon.Block037.half0619Geometry half0619 = true :=
  (Bool.and_eq_true_iff.mp half0619_checked).1
theorem half0619_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0619.rows
    GramData.Hexagon.Block037.half0619Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0619Plan = true :=
  (Bool.and_eq_true_iff.mp half0619_checked).2

private theorem half0620_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0620, GramData.Hexagon.Block037.half0620Geometry, half0620, half0620Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0620_check : check GramData.Hexagon.Block037.half0620 GramData.Hexagon.Block037.half0620Geometry half0620 = true :=
  (Bool.and_eq_true_iff.mp half0620_checked).1
theorem half0620_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0620.rows
    GramData.Hexagon.Block037.half0620Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0620Plan = true :=
  (Bool.and_eq_true_iff.mp half0620_checked).2

private theorem half0621_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0621, GramData.Hexagon.Block037.half0621Geometry, half0621, half0621Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0621_check : check GramData.Hexagon.Block037.half0621 GramData.Hexagon.Block037.half0621Geometry half0621 = true :=
  (Bool.and_eq_true_iff.mp half0621_checked).1
theorem half0621_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0621.rows
    GramData.Hexagon.Block037.half0621Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0621Plan = true :=
  (Bool.and_eq_true_iff.mp half0621_checked).2

private theorem half0622_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0622, GramData.Hexagon.Block037.half0622Geometry, half0622, half0622Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0622_check : check GramData.Hexagon.Block037.half0622 GramData.Hexagon.Block037.half0622Geometry half0622 = true :=
  (Bool.and_eq_true_iff.mp half0622_checked).1
theorem half0622_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0622.rows
    GramData.Hexagon.Block037.half0622Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0622Plan = true :=
  (Bool.and_eq_true_iff.mp half0622_checked).2

private theorem half0623_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0623, GramData.Hexagon.Block037.half0623Geometry, half0623, half0623Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0623_check : check GramData.Hexagon.Block037.half0623 GramData.Hexagon.Block037.half0623Geometry half0623 = true :=
  (Bool.and_eq_true_iff.mp half0623_checked).1
theorem half0623_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0623.rows
    GramData.Hexagon.Block037.half0623Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0623Plan = true :=
  (Bool.and_eq_true_iff.mp half0623_checked).2

private theorem half0624_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0624, GramData.Hexagon.Block037.half0624Geometry, half0624, half0624Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0624_check : check GramData.Hexagon.Block037.half0624 GramData.Hexagon.Block037.half0624Geometry half0624 = true :=
  (Bool.and_eq_true_iff.mp half0624_checked).1
theorem half0624_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0624.rows
    GramData.Hexagon.Block037.half0624Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0624Plan = true :=
  (Bool.and_eq_true_iff.mp half0624_checked).2

private theorem half0625_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0625, GramData.Hexagon.Block037.half0625Geometry, half0625, half0625Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0625_check : check GramData.Hexagon.Block037.half0625 GramData.Hexagon.Block037.half0625Geometry half0625 = true :=
  (Bool.and_eq_true_iff.mp half0625_checked).1
theorem half0625_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0625.rows
    GramData.Hexagon.Block037.half0625Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0625Plan = true :=
  (Bool.and_eq_true_iff.mp half0625_checked).2

private theorem half0626_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0626, GramData.Hexagon.Block037.half0626Geometry, half0626, half0626Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0626_check : check GramData.Hexagon.Block037.half0626 GramData.Hexagon.Block037.half0626Geometry half0626 = true :=
  (Bool.and_eq_true_iff.mp half0626_checked).1
theorem half0626_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0626.rows
    GramData.Hexagon.Block037.half0626Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0626Plan = true :=
  (Bool.and_eq_true_iff.mp half0626_checked).2

private theorem half0627_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0627, GramData.Hexagon.Block037.half0627Geometry, half0627, half0627Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0627_check : check GramData.Hexagon.Block037.half0627 GramData.Hexagon.Block037.half0627Geometry half0627 = true :=
  (Bool.and_eq_true_iff.mp half0627_checked).1
theorem half0627_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0627.rows
    GramData.Hexagon.Block037.half0627Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0627Plan = true :=
  (Bool.and_eq_true_iff.mp half0627_checked).2

private theorem half0628_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0628, GramData.Hexagon.Block037.half0628Geometry, half0628, half0628Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0628_check : check GramData.Hexagon.Block037.half0628 GramData.Hexagon.Block037.half0628Geometry half0628 = true :=
  (Bool.and_eq_true_iff.mp half0628_checked).1
theorem half0628_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0628.rows
    GramData.Hexagon.Block037.half0628Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0628Plan = true :=
  (Bool.and_eq_true_iff.mp half0628_checked).2

private theorem half0629_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0629, GramData.Hexagon.Block037.half0629Geometry, half0629, half0629Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0629_check : check GramData.Hexagon.Block037.half0629 GramData.Hexagon.Block037.half0629Geometry half0629 = true :=
  (Bool.and_eq_true_iff.mp half0629_checked).1
theorem half0629_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0629.rows
    GramData.Hexagon.Block037.half0629Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0629Plan = true :=
  (Bool.and_eq_true_iff.mp half0629_checked).2

private theorem half0630_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0630, GramData.Hexagon.Block037.half0630Geometry, half0630, half0630Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0630_check : check GramData.Hexagon.Block037.half0630 GramData.Hexagon.Block037.half0630Geometry half0630 = true :=
  (Bool.and_eq_true_iff.mp half0630_checked).1
theorem half0630_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0630.rows
    GramData.Hexagon.Block037.half0630Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0630Plan = true :=
  (Bool.and_eq_true_iff.mp half0630_checked).2

private theorem half0631_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block037.half0631, GramData.Hexagon.Block037.half0631Geometry, half0631, half0631Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0631_check : check GramData.Hexagon.Block037.half0631 GramData.Hexagon.Block037.half0631Geometry half0631 = true :=
  (Bool.and_eq_true_iff.mp half0631_checked).1
theorem half0631_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block037.half0631.rows
    GramData.Hexagon.Block037.half0631Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0631Plan = true :=
  (Bool.and_eq_true_iff.mp half0631_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block037
