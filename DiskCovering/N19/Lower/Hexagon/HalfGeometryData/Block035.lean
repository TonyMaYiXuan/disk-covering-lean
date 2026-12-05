module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block035
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block035
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block035
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 -33k8cj 1 -fdkc4m 1 -6366q1 1 @8,1 v9hke @4,1 2zlydj 4g6w4d 3yaklu -6kg99v 1 f6eo01 1 -eypl0t 1 71hxej @i,3 6366q0 1 -gjdgxt 2 -1 2 \
@4,1 15t4t8 -1 6366q2 5lze80 5q270a 2l4xlt 1 gc1l78 @m,5 @i,4 @18,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r -eqhd19 1 7ialb7 @1y,5 @4,1 n2z3e @4,1 1f4el8 0 \
2x4zf9 442acf 1 g0o3jt @2g,7 @14,2 @q,2 -7ialb8 @m,3 @4,1 @m,3 -9aneb6 1 dof7ge @m,r @1u,d 3n1n83 @1u,l @m,1 @1u,l @m,9 -dyovli 1 8v0mlm @1y,5 @4,1 rshfs \
@4,1 1cq1ag 0 3ww3kx 5lobuo 1 fk6c8w @e,6 @14,3 @q,2 -8v0mln @m,3 @4,1 @m,3 -aji7hy 1 cqqrtm @32,7 @m,m @3o,a 1nnqhh 2mnb46 @3o,k @m,2 @3o,k @m,a"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0584 : Certificate := decoded.getD 0 defaultCertificate
def half0584Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0585 : Certificate := decoded.getD 1 defaultCertificate
def half0585Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0586 : Certificate := decoded.getD 2 defaultCertificate
def half0586Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0587 : Certificate := decoded.getD 3 defaultCertificate
def half0587Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0588 : Certificate := decoded.getD 4 defaultCertificate
def half0588Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0589 : Certificate := decoded.getD 5 defaultCertificate
def half0589Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0590 : Certificate := decoded.getD 6 defaultCertificate
def half0590Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0591 : Certificate := decoded.getD 7 defaultCertificate
def half0591Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0592 : Certificate := decoded.getD 8 defaultCertificate
def half0592Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0593 : Certificate := decoded.getD 9 defaultCertificate
def half0593Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0594 : Certificate := decoded.getD 10 defaultCertificate
def half0594Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0595 : Certificate := decoded.getD 11 defaultCertificate
def half0595Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0596 : Certificate := decoded.getD 12 defaultCertificate
def half0596Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0597 : Certificate := decoded.getD 13 defaultCertificate
def half0597Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0598 : Certificate := decoded.getD 14 defaultCertificate
def half0598Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0599 : Certificate := decoded.getD 15 defaultCertificate
def half0599Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block035.half0584, GramData.Block035.half0584Geometry, half0584, half0584Plan⟩,
  ⟨GramData.Block035.half0585, GramData.Block035.half0585Geometry, half0585, half0585Plan⟩,
  ⟨GramData.Block035.half0586, GramData.Block035.half0586Geometry, half0586, half0586Plan⟩,
  ⟨GramData.Block035.half0587, GramData.Block035.half0587Geometry, half0587, half0587Plan⟩,
  ⟨GramData.Block035.half0588, GramData.Block035.half0588Geometry, half0588, half0588Plan⟩,
  ⟨GramData.Block035.half0589, GramData.Block035.half0589Geometry, half0589, half0589Plan⟩,
  ⟨GramData.Block035.half0590, GramData.Block035.half0590Geometry, half0590, half0590Plan⟩,
  ⟨GramData.Block035.half0591, GramData.Block035.half0591Geometry, half0591, half0591Plan⟩,
  ⟨GramData.Block035.half0592, GramData.Block035.half0592Geometry, half0592, half0592Plan⟩,
  ⟨GramData.Block035.half0593, GramData.Block035.half0593Geometry, half0593, half0593Plan⟩,
  ⟨GramData.Block035.half0594, GramData.Block035.half0594Geometry, half0594, half0594Plan⟩,
  ⟨GramData.Block035.half0595, GramData.Block035.half0595Geometry, half0595, half0595Plan⟩,
  ⟨GramData.Block035.half0596, GramData.Block035.half0596Geometry, half0596, half0596Plan⟩,
  ⟨GramData.Block035.half0597, GramData.Block035.half0597Geometry, half0597, half0597Plan⟩,
  ⟨GramData.Block035.half0598, GramData.Block035.half0598Geometry, half0598, half0598Plan⟩,
  ⟨GramData.Block035.half0599, GramData.Block035.half0599Geometry, half0599, half0599Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0584_checked : Entry.check
    ⟨GramData.Block035.half0584, GramData.Block035.half0584Geometry, half0584, half0584Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0584_check : check GramData.Block035.half0584 GramData.Block035.half0584Geometry half0584 = true :=
  (Bool.and_eq_true_iff.mp half0584_checked).1
theorem half0584_plan_check : HalfRowSemantics.check GramData.Block035.half0584.rows
    GramData.Block035.half0584Geometry HalfCapacityData.lines half0584Plan = true :=
  (Bool.and_eq_true_iff.mp half0584_checked).2

private theorem half0585_checked : Entry.check
    ⟨GramData.Block035.half0585, GramData.Block035.half0585Geometry, half0585, half0585Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0585_check : check GramData.Block035.half0585 GramData.Block035.half0585Geometry half0585 = true :=
  (Bool.and_eq_true_iff.mp half0585_checked).1
theorem half0585_plan_check : HalfRowSemantics.check GramData.Block035.half0585.rows
    GramData.Block035.half0585Geometry HalfCapacityData.lines half0585Plan = true :=
  (Bool.and_eq_true_iff.mp half0585_checked).2

private theorem half0586_checked : Entry.check
    ⟨GramData.Block035.half0586, GramData.Block035.half0586Geometry, half0586, half0586Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0586_check : check GramData.Block035.half0586 GramData.Block035.half0586Geometry half0586 = true :=
  (Bool.and_eq_true_iff.mp half0586_checked).1
theorem half0586_plan_check : HalfRowSemantics.check GramData.Block035.half0586.rows
    GramData.Block035.half0586Geometry HalfCapacityData.lines half0586Plan = true :=
  (Bool.and_eq_true_iff.mp half0586_checked).2

private theorem half0587_checked : Entry.check
    ⟨GramData.Block035.half0587, GramData.Block035.half0587Geometry, half0587, half0587Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0587_check : check GramData.Block035.half0587 GramData.Block035.half0587Geometry half0587 = true :=
  (Bool.and_eq_true_iff.mp half0587_checked).1
theorem half0587_plan_check : HalfRowSemantics.check GramData.Block035.half0587.rows
    GramData.Block035.half0587Geometry HalfCapacityData.lines half0587Plan = true :=
  (Bool.and_eq_true_iff.mp half0587_checked).2

private theorem half0588_checked : Entry.check
    ⟨GramData.Block035.half0588, GramData.Block035.half0588Geometry, half0588, half0588Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0588_check : check GramData.Block035.half0588 GramData.Block035.half0588Geometry half0588 = true :=
  (Bool.and_eq_true_iff.mp half0588_checked).1
theorem half0588_plan_check : HalfRowSemantics.check GramData.Block035.half0588.rows
    GramData.Block035.half0588Geometry HalfCapacityData.lines half0588Plan = true :=
  (Bool.and_eq_true_iff.mp half0588_checked).2

private theorem half0589_checked : Entry.check
    ⟨GramData.Block035.half0589, GramData.Block035.half0589Geometry, half0589, half0589Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0589_check : check GramData.Block035.half0589 GramData.Block035.half0589Geometry half0589 = true :=
  (Bool.and_eq_true_iff.mp half0589_checked).1
theorem half0589_plan_check : HalfRowSemantics.check GramData.Block035.half0589.rows
    GramData.Block035.half0589Geometry HalfCapacityData.lines half0589Plan = true :=
  (Bool.and_eq_true_iff.mp half0589_checked).2

private theorem half0590_checked : Entry.check
    ⟨GramData.Block035.half0590, GramData.Block035.half0590Geometry, half0590, half0590Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0590_check : check GramData.Block035.half0590 GramData.Block035.half0590Geometry half0590 = true :=
  (Bool.and_eq_true_iff.mp half0590_checked).1
theorem half0590_plan_check : HalfRowSemantics.check GramData.Block035.half0590.rows
    GramData.Block035.half0590Geometry HalfCapacityData.lines half0590Plan = true :=
  (Bool.and_eq_true_iff.mp half0590_checked).2

private theorem half0591_checked : Entry.check
    ⟨GramData.Block035.half0591, GramData.Block035.half0591Geometry, half0591, half0591Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0591_check : check GramData.Block035.half0591 GramData.Block035.half0591Geometry half0591 = true :=
  (Bool.and_eq_true_iff.mp half0591_checked).1
theorem half0591_plan_check : HalfRowSemantics.check GramData.Block035.half0591.rows
    GramData.Block035.half0591Geometry HalfCapacityData.lines half0591Plan = true :=
  (Bool.and_eq_true_iff.mp half0591_checked).2

private theorem half0592_checked : Entry.check
    ⟨GramData.Block035.half0592, GramData.Block035.half0592Geometry, half0592, half0592Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0592_check : check GramData.Block035.half0592 GramData.Block035.half0592Geometry half0592 = true :=
  (Bool.and_eq_true_iff.mp half0592_checked).1
theorem half0592_plan_check : HalfRowSemantics.check GramData.Block035.half0592.rows
    GramData.Block035.half0592Geometry HalfCapacityData.lines half0592Plan = true :=
  (Bool.and_eq_true_iff.mp half0592_checked).2

private theorem half0593_checked : Entry.check
    ⟨GramData.Block035.half0593, GramData.Block035.half0593Geometry, half0593, half0593Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0593_check : check GramData.Block035.half0593 GramData.Block035.half0593Geometry half0593 = true :=
  (Bool.and_eq_true_iff.mp half0593_checked).1
theorem half0593_plan_check : HalfRowSemantics.check GramData.Block035.half0593.rows
    GramData.Block035.half0593Geometry HalfCapacityData.lines half0593Plan = true :=
  (Bool.and_eq_true_iff.mp half0593_checked).2

private theorem half0594_checked : Entry.check
    ⟨GramData.Block035.half0594, GramData.Block035.half0594Geometry, half0594, half0594Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0594_check : check GramData.Block035.half0594 GramData.Block035.half0594Geometry half0594 = true :=
  (Bool.and_eq_true_iff.mp half0594_checked).1
theorem half0594_plan_check : HalfRowSemantics.check GramData.Block035.half0594.rows
    GramData.Block035.half0594Geometry HalfCapacityData.lines half0594Plan = true :=
  (Bool.and_eq_true_iff.mp half0594_checked).2

private theorem half0595_checked : Entry.check
    ⟨GramData.Block035.half0595, GramData.Block035.half0595Geometry, half0595, half0595Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0595_check : check GramData.Block035.half0595 GramData.Block035.half0595Geometry half0595 = true :=
  (Bool.and_eq_true_iff.mp half0595_checked).1
theorem half0595_plan_check : HalfRowSemantics.check GramData.Block035.half0595.rows
    GramData.Block035.half0595Geometry HalfCapacityData.lines half0595Plan = true :=
  (Bool.and_eq_true_iff.mp half0595_checked).2

private theorem half0596_checked : Entry.check
    ⟨GramData.Block035.half0596, GramData.Block035.half0596Geometry, half0596, half0596Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0596_check : check GramData.Block035.half0596 GramData.Block035.half0596Geometry half0596 = true :=
  (Bool.and_eq_true_iff.mp half0596_checked).1
theorem half0596_plan_check : HalfRowSemantics.check GramData.Block035.half0596.rows
    GramData.Block035.half0596Geometry HalfCapacityData.lines half0596Plan = true :=
  (Bool.and_eq_true_iff.mp half0596_checked).2

private theorem half0597_checked : Entry.check
    ⟨GramData.Block035.half0597, GramData.Block035.half0597Geometry, half0597, half0597Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0597_check : check GramData.Block035.half0597 GramData.Block035.half0597Geometry half0597 = true :=
  (Bool.and_eq_true_iff.mp half0597_checked).1
theorem half0597_plan_check : HalfRowSemantics.check GramData.Block035.half0597.rows
    GramData.Block035.half0597Geometry HalfCapacityData.lines half0597Plan = true :=
  (Bool.and_eq_true_iff.mp half0597_checked).2

private theorem half0598_checked : Entry.check
    ⟨GramData.Block035.half0598, GramData.Block035.half0598Geometry, half0598, half0598Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0598_check : check GramData.Block035.half0598 GramData.Block035.half0598Geometry half0598 = true :=
  (Bool.and_eq_true_iff.mp half0598_checked).1
theorem half0598_plan_check : HalfRowSemantics.check GramData.Block035.half0598.rows
    GramData.Block035.half0598Geometry HalfCapacityData.lines half0598Plan = true :=
  (Bool.and_eq_true_iff.mp half0598_checked).2

private theorem half0599_checked : Entry.check
    ⟨GramData.Block035.half0599, GramData.Block035.half0599Geometry, half0599, half0599Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0599_check : check GramData.Block035.half0599 GramData.Block035.half0599Geometry half0599 = true :=
  (Bool.and_eq_true_iff.mp half0599_checked).1
theorem half0599_plan_check : HalfRowSemantics.check GramData.Block035.half0599.rows
    GramData.Block035.half0599Geometry HalfCapacityData.lines half0599Plan = true :=
  (Bool.and_eq_true_iff.mp half0599_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block035
