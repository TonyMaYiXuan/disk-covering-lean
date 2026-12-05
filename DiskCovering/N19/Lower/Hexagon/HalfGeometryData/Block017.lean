module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block017
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block017
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block017
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 -6366q1 1 -eqhd19 1 -7ialb8 1 @8,1 n2z3e @4,1 1f4el8 0 2wy7p7 -9aneb6 1 dof7ge 1 -eypl0t 1 71hxej @i,3 7ialb7 @i,2 1 6366q0 @m,3 \
@4,1 @m,2 3mpeo7 442acf 1 g0o3jt @m,5 @18,d @m,1 @18,8 @m,m -dyovli 1 8v0mlm @1y,5 @4,1 rshfs @4,1 1cq1ag 0 3wf0bs 5lobuo 1 fk6c8w @e,6 @14,3 @q,2 \
-8v0mln @m,3 @4,1 @m,3 -aji7hy 1 cqqrtm @32,7 @m,k -c20bsk 1 bbk7xd @1y,5 @4,1 1wojsz @4,1 2gjlbs 0 3b9mrx 8f2ivb 1 e8gosr @e,6 @14,3 @q,2 -bbk7xe @m,3 \
@4,1 @m,3 -bozr32 1 bozr31 @32,7 @m,k @1u,d 39i93w @1u,l @m,1 @1u,l @m,9 @1u,d 4js0lj @1u,l @m,1 @1u,l @m,9"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0296 : Certificate := decoded.getD 0 defaultCertificate
def half0296Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0297 : Certificate := decoded.getD 1 defaultCertificate
def half0297Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0298 : Certificate := decoded.getD 2 defaultCertificate
def half0298Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0299 : Certificate := decoded.getD 3 defaultCertificate
def half0299Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0300 : Certificate := decoded.getD 4 defaultCertificate
def half0300Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0301 : Certificate := decoded.getD 5 defaultCertificate
def half0301Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0302 : Certificate := decoded.getD 6 defaultCertificate
def half0302Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0303 : Certificate := decoded.getD 7 defaultCertificate
def half0303Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0304 : Certificate := decoded.getD 8 defaultCertificate
def half0304Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0305 : Certificate := decoded.getD 9 defaultCertificate
def half0305Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0306 : Certificate := decoded.getD 10 defaultCertificate
def half0306Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0307 : Certificate := decoded.getD 11 defaultCertificate
def half0307Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0308 : Certificate := decoded.getD 12 defaultCertificate
def half0308Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0309 : Certificate := decoded.getD 13 defaultCertificate
def half0309Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0310 : Certificate := decoded.getD 14 defaultCertificate
def half0310Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0311 : Certificate := decoded.getD 15 defaultCertificate
def half0311Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block017.half0296, GramData.Block017.half0296Geometry, half0296, half0296Plan⟩,
  ⟨GramData.Block017.half0297, GramData.Block017.half0297Geometry, half0297, half0297Plan⟩,
  ⟨GramData.Block017.half0298, GramData.Block017.half0298Geometry, half0298, half0298Plan⟩,
  ⟨GramData.Block017.half0299, GramData.Block017.half0299Geometry, half0299, half0299Plan⟩,
  ⟨GramData.Block017.half0300, GramData.Block017.half0300Geometry, half0300, half0300Plan⟩,
  ⟨GramData.Block017.half0301, GramData.Block017.half0301Geometry, half0301, half0301Plan⟩,
  ⟨GramData.Block017.half0302, GramData.Block017.half0302Geometry, half0302, half0302Plan⟩,
  ⟨GramData.Block017.half0303, GramData.Block017.half0303Geometry, half0303, half0303Plan⟩,
  ⟨GramData.Block017.half0304, GramData.Block017.half0304Geometry, half0304, half0304Plan⟩,
  ⟨GramData.Block017.half0305, GramData.Block017.half0305Geometry, half0305, half0305Plan⟩,
  ⟨GramData.Block017.half0306, GramData.Block017.half0306Geometry, half0306, half0306Plan⟩,
  ⟨GramData.Block017.half0307, GramData.Block017.half0307Geometry, half0307, half0307Plan⟩,
  ⟨GramData.Block017.half0308, GramData.Block017.half0308Geometry, half0308, half0308Plan⟩,
  ⟨GramData.Block017.half0309, GramData.Block017.half0309Geometry, half0309, half0309Plan⟩,
  ⟨GramData.Block017.half0310, GramData.Block017.half0310Geometry, half0310, half0310Plan⟩,
  ⟨GramData.Block017.half0311, GramData.Block017.half0311Geometry, half0311, half0311Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0296_checked : Entry.check
    ⟨GramData.Block017.half0296, GramData.Block017.half0296Geometry, half0296, half0296Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0296_check : check GramData.Block017.half0296 GramData.Block017.half0296Geometry half0296 = true :=
  (Bool.and_eq_true_iff.mp half0296_checked).1
theorem half0296_plan_check : HalfRowSemantics.check GramData.Block017.half0296.rows
    GramData.Block017.half0296Geometry HalfCapacityData.lines half0296Plan = true :=
  (Bool.and_eq_true_iff.mp half0296_checked).2

private theorem half0297_checked : Entry.check
    ⟨GramData.Block017.half0297, GramData.Block017.half0297Geometry, half0297, half0297Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0297_check : check GramData.Block017.half0297 GramData.Block017.half0297Geometry half0297 = true :=
  (Bool.and_eq_true_iff.mp half0297_checked).1
theorem half0297_plan_check : HalfRowSemantics.check GramData.Block017.half0297.rows
    GramData.Block017.half0297Geometry HalfCapacityData.lines half0297Plan = true :=
  (Bool.and_eq_true_iff.mp half0297_checked).2

private theorem half0298_checked : Entry.check
    ⟨GramData.Block017.half0298, GramData.Block017.half0298Geometry, half0298, half0298Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0298_check : check GramData.Block017.half0298 GramData.Block017.half0298Geometry half0298 = true :=
  (Bool.and_eq_true_iff.mp half0298_checked).1
theorem half0298_plan_check : HalfRowSemantics.check GramData.Block017.half0298.rows
    GramData.Block017.half0298Geometry HalfCapacityData.lines half0298Plan = true :=
  (Bool.and_eq_true_iff.mp half0298_checked).2

private theorem half0299_checked : Entry.check
    ⟨GramData.Block017.half0299, GramData.Block017.half0299Geometry, half0299, half0299Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0299_check : check GramData.Block017.half0299 GramData.Block017.half0299Geometry half0299 = true :=
  (Bool.and_eq_true_iff.mp half0299_checked).1
theorem half0299_plan_check : HalfRowSemantics.check GramData.Block017.half0299.rows
    GramData.Block017.half0299Geometry HalfCapacityData.lines half0299Plan = true :=
  (Bool.and_eq_true_iff.mp half0299_checked).2

private theorem half0300_checked : Entry.check
    ⟨GramData.Block017.half0300, GramData.Block017.half0300Geometry, half0300, half0300Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0300_check : check GramData.Block017.half0300 GramData.Block017.half0300Geometry half0300 = true :=
  (Bool.and_eq_true_iff.mp half0300_checked).1
theorem half0300_plan_check : HalfRowSemantics.check GramData.Block017.half0300.rows
    GramData.Block017.half0300Geometry HalfCapacityData.lines half0300Plan = true :=
  (Bool.and_eq_true_iff.mp half0300_checked).2

private theorem half0301_checked : Entry.check
    ⟨GramData.Block017.half0301, GramData.Block017.half0301Geometry, half0301, half0301Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0301_check : check GramData.Block017.half0301 GramData.Block017.half0301Geometry half0301 = true :=
  (Bool.and_eq_true_iff.mp half0301_checked).1
theorem half0301_plan_check : HalfRowSemantics.check GramData.Block017.half0301.rows
    GramData.Block017.half0301Geometry HalfCapacityData.lines half0301Plan = true :=
  (Bool.and_eq_true_iff.mp half0301_checked).2

private theorem half0302_checked : Entry.check
    ⟨GramData.Block017.half0302, GramData.Block017.half0302Geometry, half0302, half0302Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0302_check : check GramData.Block017.half0302 GramData.Block017.half0302Geometry half0302 = true :=
  (Bool.and_eq_true_iff.mp half0302_checked).1
theorem half0302_plan_check : HalfRowSemantics.check GramData.Block017.half0302.rows
    GramData.Block017.half0302Geometry HalfCapacityData.lines half0302Plan = true :=
  (Bool.and_eq_true_iff.mp half0302_checked).2

private theorem half0303_checked : Entry.check
    ⟨GramData.Block017.half0303, GramData.Block017.half0303Geometry, half0303, half0303Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0303_check : check GramData.Block017.half0303 GramData.Block017.half0303Geometry half0303 = true :=
  (Bool.and_eq_true_iff.mp half0303_checked).1
theorem half0303_plan_check : HalfRowSemantics.check GramData.Block017.half0303.rows
    GramData.Block017.half0303Geometry HalfCapacityData.lines half0303Plan = true :=
  (Bool.and_eq_true_iff.mp half0303_checked).2

private theorem half0304_checked : Entry.check
    ⟨GramData.Block017.half0304, GramData.Block017.half0304Geometry, half0304, half0304Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0304_check : check GramData.Block017.half0304 GramData.Block017.half0304Geometry half0304 = true :=
  (Bool.and_eq_true_iff.mp half0304_checked).1
theorem half0304_plan_check : HalfRowSemantics.check GramData.Block017.half0304.rows
    GramData.Block017.half0304Geometry HalfCapacityData.lines half0304Plan = true :=
  (Bool.and_eq_true_iff.mp half0304_checked).2

private theorem half0305_checked : Entry.check
    ⟨GramData.Block017.half0305, GramData.Block017.half0305Geometry, half0305, half0305Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0305_check : check GramData.Block017.half0305 GramData.Block017.half0305Geometry half0305 = true :=
  (Bool.and_eq_true_iff.mp half0305_checked).1
theorem half0305_plan_check : HalfRowSemantics.check GramData.Block017.half0305.rows
    GramData.Block017.half0305Geometry HalfCapacityData.lines half0305Plan = true :=
  (Bool.and_eq_true_iff.mp half0305_checked).2

private theorem half0306_checked : Entry.check
    ⟨GramData.Block017.half0306, GramData.Block017.half0306Geometry, half0306, half0306Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0306_check : check GramData.Block017.half0306 GramData.Block017.half0306Geometry half0306 = true :=
  (Bool.and_eq_true_iff.mp half0306_checked).1
theorem half0306_plan_check : HalfRowSemantics.check GramData.Block017.half0306.rows
    GramData.Block017.half0306Geometry HalfCapacityData.lines half0306Plan = true :=
  (Bool.and_eq_true_iff.mp half0306_checked).2

private theorem half0307_checked : Entry.check
    ⟨GramData.Block017.half0307, GramData.Block017.half0307Geometry, half0307, half0307Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0307_check : check GramData.Block017.half0307 GramData.Block017.half0307Geometry half0307 = true :=
  (Bool.and_eq_true_iff.mp half0307_checked).1
theorem half0307_plan_check : HalfRowSemantics.check GramData.Block017.half0307.rows
    GramData.Block017.half0307Geometry HalfCapacityData.lines half0307Plan = true :=
  (Bool.and_eq_true_iff.mp half0307_checked).2

private theorem half0308_checked : Entry.check
    ⟨GramData.Block017.half0308, GramData.Block017.half0308Geometry, half0308, half0308Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0308_check : check GramData.Block017.half0308 GramData.Block017.half0308Geometry half0308 = true :=
  (Bool.and_eq_true_iff.mp half0308_checked).1
theorem half0308_plan_check : HalfRowSemantics.check GramData.Block017.half0308.rows
    GramData.Block017.half0308Geometry HalfCapacityData.lines half0308Plan = true :=
  (Bool.and_eq_true_iff.mp half0308_checked).2

private theorem half0309_checked : Entry.check
    ⟨GramData.Block017.half0309, GramData.Block017.half0309Geometry, half0309, half0309Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0309_check : check GramData.Block017.half0309 GramData.Block017.half0309Geometry half0309 = true :=
  (Bool.and_eq_true_iff.mp half0309_checked).1
theorem half0309_plan_check : HalfRowSemantics.check GramData.Block017.half0309.rows
    GramData.Block017.half0309Geometry HalfCapacityData.lines half0309Plan = true :=
  (Bool.and_eq_true_iff.mp half0309_checked).2

private theorem half0310_checked : Entry.check
    ⟨GramData.Block017.half0310, GramData.Block017.half0310Geometry, half0310, half0310Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0310_check : check GramData.Block017.half0310 GramData.Block017.half0310Geometry half0310 = true :=
  (Bool.and_eq_true_iff.mp half0310_checked).1
theorem half0310_plan_check : HalfRowSemantics.check GramData.Block017.half0310.rows
    GramData.Block017.half0310Geometry HalfCapacityData.lines half0310Plan = true :=
  (Bool.and_eq_true_iff.mp half0310_checked).2

private theorem half0311_checked : Entry.check
    ⟨GramData.Block017.half0311, GramData.Block017.half0311Geometry, half0311, half0311Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0311_check : check GramData.Block017.half0311 GramData.Block017.half0311Geometry half0311 = true :=
  (Bool.and_eq_true_iff.mp half0311_checked).1
theorem half0311_plan_check : HalfRowSemantics.check GramData.Block017.half0311.rows
    GramData.Block017.half0311Geometry HalfCapacityData.lines half0311Plan = true :=
  (Bool.and_eq_true_iff.mp half0311_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block017
