module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block006
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block006
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block006
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -dyovli 1 8v0mlm 1 -fdkc4m 1 6366q0 @4,2 1evgj5 @4,1 2rufvn 0 3sloxm 5lobuo 1 fk6c8w 1 -eypl0t 1 71hxej @i,3 -6366q1 1 @q,2 -8v0mln @m,3 @4,1 \
@m,3 -9aneb6 1 dof7ge @m,r -c20bsk 1 bbk7xd @m,3 @1y,2 @4,1 1wojsz @4,1 2gjlbs 0 4dbr9h 8f2ivb 1 e8gosr @e,6 @14,3 @q,2 -bbk7xe @m,3 @4,1 @m,3 -bozr32 1 \
bozr31 @18,5 @m,o @3o,b 2f77l4 @3o,l @m,1 @3o,l @m,9 -eqhd19 1 7ialb7 @1u,6 n2z3e @4,1 1f4el8 0 21ruxb 442acf 1 g0o3jt @18,9 @q,2 -7ialb8 @m,3 @4,1 @m,3 \
@1u,c @m,i @3o,4 @1y,4 @4,1 rshfs @4,1 1cq1ag 0 2geg56 @3o,4 @e,5 @14,3 @32,4 @m,2 @4,1 @m,3 -aji7hy 1 cqqrtm @32,7 @m,m @3o,b 3mpeo7 @3o,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0105 : Certificate := decoded.getD 0 defaultCertificate
def half0105Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0106 : Certificate := decoded.getD 1 defaultCertificate
def half0106Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0107 : Certificate := decoded.getD 2 defaultCertificate
def half0107Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0108 : Certificate := decoded.getD 3 defaultCertificate
def half0108Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0109 : Certificate := decoded.getD 4 defaultCertificate
def half0109Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0110 : Certificate := decoded.getD 5 defaultCertificate
def half0110Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0114 : Certificate := decoded.getD 6 defaultCertificate
def half0114Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0115 : Certificate := decoded.getD 7 defaultCertificate
def half0115Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0116 : Certificate := decoded.getD 8 defaultCertificate
def half0116Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0117 : Certificate := decoded.getD 9 defaultCertificate
def half0117Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0118 : Certificate := decoded.getD 10 defaultCertificate
def half0118Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0119 : Certificate := decoded.getD 11 defaultCertificate
def half0119Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0120 : Certificate := decoded.getD 12 defaultCertificate
def half0120Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0121 : Certificate := decoded.getD 13 defaultCertificate
def half0121Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0122 : Certificate := decoded.getD 14 defaultCertificate
def half0122Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0123 : Certificate := decoded.getD 15 defaultCertificate
def half0123Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block006.half0105, GramData.Block006.half0105Geometry, half0105, half0105Plan⟩,
  ⟨GramData.Block006.half0106, GramData.Block006.half0106Geometry, half0106, half0106Plan⟩,
  ⟨GramData.Block006.half0107, GramData.Block006.half0107Geometry, half0107, half0107Plan⟩,
  ⟨GramData.Block006.half0108, GramData.Block006.half0108Geometry, half0108, half0108Plan⟩,
  ⟨GramData.Block006.half0109, GramData.Block006.half0109Geometry, half0109, half0109Plan⟩,
  ⟨GramData.Block006.half0110, GramData.Block006.half0110Geometry, half0110, half0110Plan⟩,
  ⟨GramData.Block006.half0114, GramData.Block006.half0114Geometry, half0114, half0114Plan⟩,
  ⟨GramData.Block006.half0115, GramData.Block006.half0115Geometry, half0115, half0115Plan⟩,
  ⟨GramData.Block006.half0116, GramData.Block006.half0116Geometry, half0116, half0116Plan⟩,
  ⟨GramData.Block006.half0117, GramData.Block006.half0117Geometry, half0117, half0117Plan⟩,
  ⟨GramData.Block006.half0118, GramData.Block006.half0118Geometry, half0118, half0118Plan⟩,
  ⟨GramData.Block006.half0119, GramData.Block006.half0119Geometry, half0119, half0119Plan⟩,
  ⟨GramData.Block006.half0120, GramData.Block006.half0120Geometry, half0120, half0120Plan⟩,
  ⟨GramData.Block006.half0121, GramData.Block006.half0121Geometry, half0121, half0121Plan⟩,
  ⟨GramData.Block006.half0122, GramData.Block006.half0122Geometry, half0122, half0122Plan⟩,
  ⟨GramData.Block006.half0123, GramData.Block006.half0123Geometry, half0123, half0123Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0105_checked : Entry.check
    ⟨GramData.Block006.half0105, GramData.Block006.half0105Geometry, half0105, half0105Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0105_check : check GramData.Block006.half0105 GramData.Block006.half0105Geometry half0105 = true :=
  (Bool.and_eq_true_iff.mp half0105_checked).1
theorem half0105_plan_check : HalfRowSemantics.check GramData.Block006.half0105.rows
    GramData.Block006.half0105Geometry HalfCapacityData.lines half0105Plan = true :=
  (Bool.and_eq_true_iff.mp half0105_checked).2

private theorem half0106_checked : Entry.check
    ⟨GramData.Block006.half0106, GramData.Block006.half0106Geometry, half0106, half0106Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0106_check : check GramData.Block006.half0106 GramData.Block006.half0106Geometry half0106 = true :=
  (Bool.and_eq_true_iff.mp half0106_checked).1
theorem half0106_plan_check : HalfRowSemantics.check GramData.Block006.half0106.rows
    GramData.Block006.half0106Geometry HalfCapacityData.lines half0106Plan = true :=
  (Bool.and_eq_true_iff.mp half0106_checked).2

private theorem half0107_checked : Entry.check
    ⟨GramData.Block006.half0107, GramData.Block006.half0107Geometry, half0107, half0107Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0107_check : check GramData.Block006.half0107 GramData.Block006.half0107Geometry half0107 = true :=
  (Bool.and_eq_true_iff.mp half0107_checked).1
theorem half0107_plan_check : HalfRowSemantics.check GramData.Block006.half0107.rows
    GramData.Block006.half0107Geometry HalfCapacityData.lines half0107Plan = true :=
  (Bool.and_eq_true_iff.mp half0107_checked).2

private theorem half0108_checked : Entry.check
    ⟨GramData.Block006.half0108, GramData.Block006.half0108Geometry, half0108, half0108Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0108_check : check GramData.Block006.half0108 GramData.Block006.half0108Geometry half0108 = true :=
  (Bool.and_eq_true_iff.mp half0108_checked).1
theorem half0108_plan_check : HalfRowSemantics.check GramData.Block006.half0108.rows
    GramData.Block006.half0108Geometry HalfCapacityData.lines half0108Plan = true :=
  (Bool.and_eq_true_iff.mp half0108_checked).2

private theorem half0109_checked : Entry.check
    ⟨GramData.Block006.half0109, GramData.Block006.half0109Geometry, half0109, half0109Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0109_check : check GramData.Block006.half0109 GramData.Block006.half0109Geometry half0109 = true :=
  (Bool.and_eq_true_iff.mp half0109_checked).1
theorem half0109_plan_check : HalfRowSemantics.check GramData.Block006.half0109.rows
    GramData.Block006.half0109Geometry HalfCapacityData.lines half0109Plan = true :=
  (Bool.and_eq_true_iff.mp half0109_checked).2

private theorem half0110_checked : Entry.check
    ⟨GramData.Block006.half0110, GramData.Block006.half0110Geometry, half0110, half0110Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0110_check : check GramData.Block006.half0110 GramData.Block006.half0110Geometry half0110 = true :=
  (Bool.and_eq_true_iff.mp half0110_checked).1
theorem half0110_plan_check : HalfRowSemantics.check GramData.Block006.half0110.rows
    GramData.Block006.half0110Geometry HalfCapacityData.lines half0110Plan = true :=
  (Bool.and_eq_true_iff.mp half0110_checked).2

private theorem half0114_checked : Entry.check
    ⟨GramData.Block006.half0114, GramData.Block006.half0114Geometry, half0114, half0114Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0114_check : check GramData.Block006.half0114 GramData.Block006.half0114Geometry half0114 = true :=
  (Bool.and_eq_true_iff.mp half0114_checked).1
theorem half0114_plan_check : HalfRowSemantics.check GramData.Block006.half0114.rows
    GramData.Block006.half0114Geometry HalfCapacityData.lines half0114Plan = true :=
  (Bool.and_eq_true_iff.mp half0114_checked).2

private theorem half0115_checked : Entry.check
    ⟨GramData.Block006.half0115, GramData.Block006.half0115Geometry, half0115, half0115Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0115_check : check GramData.Block006.half0115 GramData.Block006.half0115Geometry half0115 = true :=
  (Bool.and_eq_true_iff.mp half0115_checked).1
theorem half0115_plan_check : HalfRowSemantics.check GramData.Block006.half0115.rows
    GramData.Block006.half0115Geometry HalfCapacityData.lines half0115Plan = true :=
  (Bool.and_eq_true_iff.mp half0115_checked).2

private theorem half0116_checked : Entry.check
    ⟨GramData.Block006.half0116, GramData.Block006.half0116Geometry, half0116, half0116Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0116_check : check GramData.Block006.half0116 GramData.Block006.half0116Geometry half0116 = true :=
  (Bool.and_eq_true_iff.mp half0116_checked).1
theorem half0116_plan_check : HalfRowSemantics.check GramData.Block006.half0116.rows
    GramData.Block006.half0116Geometry HalfCapacityData.lines half0116Plan = true :=
  (Bool.and_eq_true_iff.mp half0116_checked).2

private theorem half0117_checked : Entry.check
    ⟨GramData.Block006.half0117, GramData.Block006.half0117Geometry, half0117, half0117Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0117_check : check GramData.Block006.half0117 GramData.Block006.half0117Geometry half0117 = true :=
  (Bool.and_eq_true_iff.mp half0117_checked).1
theorem half0117_plan_check : HalfRowSemantics.check GramData.Block006.half0117.rows
    GramData.Block006.half0117Geometry HalfCapacityData.lines half0117Plan = true :=
  (Bool.and_eq_true_iff.mp half0117_checked).2

private theorem half0118_checked : Entry.check
    ⟨GramData.Block006.half0118, GramData.Block006.half0118Geometry, half0118, half0118Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0118_check : check GramData.Block006.half0118 GramData.Block006.half0118Geometry half0118 = true :=
  (Bool.and_eq_true_iff.mp half0118_checked).1
theorem half0118_plan_check : HalfRowSemantics.check GramData.Block006.half0118.rows
    GramData.Block006.half0118Geometry HalfCapacityData.lines half0118Plan = true :=
  (Bool.and_eq_true_iff.mp half0118_checked).2

private theorem half0119_checked : Entry.check
    ⟨GramData.Block006.half0119, GramData.Block006.half0119Geometry, half0119, half0119Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0119_check : check GramData.Block006.half0119 GramData.Block006.half0119Geometry half0119 = true :=
  (Bool.and_eq_true_iff.mp half0119_checked).1
theorem half0119_plan_check : HalfRowSemantics.check GramData.Block006.half0119.rows
    GramData.Block006.half0119Geometry HalfCapacityData.lines half0119Plan = true :=
  (Bool.and_eq_true_iff.mp half0119_checked).2

private theorem half0120_checked : Entry.check
    ⟨GramData.Block006.half0120, GramData.Block006.half0120Geometry, half0120, half0120Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0120_check : check GramData.Block006.half0120 GramData.Block006.half0120Geometry half0120 = true :=
  (Bool.and_eq_true_iff.mp half0120_checked).1
theorem half0120_plan_check : HalfRowSemantics.check GramData.Block006.half0120.rows
    GramData.Block006.half0120Geometry HalfCapacityData.lines half0120Plan = true :=
  (Bool.and_eq_true_iff.mp half0120_checked).2

private theorem half0121_checked : Entry.check
    ⟨GramData.Block006.half0121, GramData.Block006.half0121Geometry, half0121, half0121Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0121_check : check GramData.Block006.half0121 GramData.Block006.half0121Geometry half0121 = true :=
  (Bool.and_eq_true_iff.mp half0121_checked).1
theorem half0121_plan_check : HalfRowSemantics.check GramData.Block006.half0121.rows
    GramData.Block006.half0121Geometry HalfCapacityData.lines half0121Plan = true :=
  (Bool.and_eq_true_iff.mp half0121_checked).2

private theorem half0122_checked : Entry.check
    ⟨GramData.Block006.half0122, GramData.Block006.half0122Geometry, half0122, half0122Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0122_check : check GramData.Block006.half0122 GramData.Block006.half0122Geometry half0122 = true :=
  (Bool.and_eq_true_iff.mp half0122_checked).1
theorem half0122_plan_check : HalfRowSemantics.check GramData.Block006.half0122.rows
    GramData.Block006.half0122Geometry HalfCapacityData.lines half0122Plan = true :=
  (Bool.and_eq_true_iff.mp half0122_checked).2

private theorem half0123_checked : Entry.check
    ⟨GramData.Block006.half0123, GramData.Block006.half0123Geometry, half0123, half0123Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0123_check : check GramData.Block006.half0123 GramData.Block006.half0123Geometry half0123 = true :=
  (Bool.and_eq_true_iff.mp half0123_checked).1
theorem half0123_plan_check : HalfRowSemantics.check GramData.Block006.half0123.rows
    GramData.Block006.half0123Geometry HalfCapacityData.lines half0123Plan = true :=
  (Bool.and_eq_true_iff.mp half0123_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block006
