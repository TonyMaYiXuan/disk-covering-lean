module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block028
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block028
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block028
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fvqfcm 1 -4m3qwz 1 -fdkc4m 1 -6366q1 1 @8,1 i6381 @4,1 1h2ft3 0 2n5dsp -7ytnij 1 ehqak8 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 6366q0 @q,3 4m3qwy \
@m,3 @4,1 @m,3 2l4xlt 1 gc1l78 @18,r @1u,y 1a7eqy 24gnu8 @1u,k @m,2 @1u,k @m,a -g2x9fl 1 3uzjlf 1 -g8ttoz 1 33k8ci @4,2 5wk9f @4,1 rfb8y xjq93 27lsxj \
9cnud 1 gjatqw @m,5 @i,2 -33k8cj @q,3 -3uzjlg @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r @3k,4 @1y,4 @4,1 76u30 @4,1 r47bk 13ot2p 246kix 11dth3 1 gi76co @2g,7 \
@14,2 @36,4 @m,2 @4,1 @m,3 -79xf8i 1 eunuif @m,r @1u,4 @3o,5 d3ece @4,1 1ijikh 28e194 1oku8h @1u,8 @32,4 @18,4 @m,2 @4,1 @m,3 @32,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0472 : Certificate := decoded.getD 0 defaultCertificate
def half0472Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0473 : Certificate := decoded.getD 1 defaultCertificate
def half0473Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0474 : Certificate := decoded.getD 2 defaultCertificate
def half0474Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0475 : Certificate := decoded.getD 3 defaultCertificate
def half0475Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0476 : Certificate := decoded.getD 4 defaultCertificate
def half0476Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0477 : Certificate := decoded.getD 5 defaultCertificate
def half0477Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0478 : Certificate := decoded.getD 6 defaultCertificate
def half0478Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0479 : Certificate := decoded.getD 7 defaultCertificate
def half0479Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0480 : Certificate := decoded.getD 8 defaultCertificate
def half0480Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0481 : Certificate := decoded.getD 9 defaultCertificate
def half0481Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0482 : Certificate := decoded.getD 10 defaultCertificate
def half0482Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0483 : Certificate := decoded.getD 11 defaultCertificate
def half0483Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0484 : Certificate := decoded.getD 12 defaultCertificate
def half0484Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0485 : Certificate := decoded.getD 13 defaultCertificate
def half0485Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0486 : Certificate := decoded.getD 14 defaultCertificate
def half0486Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0487 : Certificate := decoded.getD 15 defaultCertificate
def half0487Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block028.half0472, GramData.Block028.half0472Geometry, half0472, half0472Plan⟩,
  ⟨GramData.Block028.half0473, GramData.Block028.half0473Geometry, half0473, half0473Plan⟩,
  ⟨GramData.Block028.half0474, GramData.Block028.half0474Geometry, half0474, half0474Plan⟩,
  ⟨GramData.Block028.half0475, GramData.Block028.half0475Geometry, half0475, half0475Plan⟩,
  ⟨GramData.Block028.half0476, GramData.Block028.half0476Geometry, half0476, half0476Plan⟩,
  ⟨GramData.Block028.half0477, GramData.Block028.half0477Geometry, half0477, half0477Plan⟩,
  ⟨GramData.Block028.half0478, GramData.Block028.half0478Geometry, half0478, half0478Plan⟩,
  ⟨GramData.Block028.half0479, GramData.Block028.half0479Geometry, half0479, half0479Plan⟩,
  ⟨GramData.Block028.half0480, GramData.Block028.half0480Geometry, half0480, half0480Plan⟩,
  ⟨GramData.Block028.half0481, GramData.Block028.half0481Geometry, half0481, half0481Plan⟩,
  ⟨GramData.Block028.half0482, GramData.Block028.half0482Geometry, half0482, half0482Plan⟩,
  ⟨GramData.Block028.half0483, GramData.Block028.half0483Geometry, half0483, half0483Plan⟩,
  ⟨GramData.Block028.half0484, GramData.Block028.half0484Geometry, half0484, half0484Plan⟩,
  ⟨GramData.Block028.half0485, GramData.Block028.half0485Geometry, half0485, half0485Plan⟩,
  ⟨GramData.Block028.half0486, GramData.Block028.half0486Geometry, half0486, half0486Plan⟩,
  ⟨GramData.Block028.half0487, GramData.Block028.half0487Geometry, half0487, half0487Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0472_checked : Entry.check
    ⟨GramData.Block028.half0472, GramData.Block028.half0472Geometry, half0472, half0472Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0472_check : check GramData.Block028.half0472 GramData.Block028.half0472Geometry half0472 = true :=
  (Bool.and_eq_true_iff.mp half0472_checked).1
theorem half0472_plan_check : HalfRowSemantics.check GramData.Block028.half0472.rows
    GramData.Block028.half0472Geometry HalfCapacityData.lines half0472Plan = true :=
  (Bool.and_eq_true_iff.mp half0472_checked).2

private theorem half0473_checked : Entry.check
    ⟨GramData.Block028.half0473, GramData.Block028.half0473Geometry, half0473, half0473Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0473_check : check GramData.Block028.half0473 GramData.Block028.half0473Geometry half0473 = true :=
  (Bool.and_eq_true_iff.mp half0473_checked).1
theorem half0473_plan_check : HalfRowSemantics.check GramData.Block028.half0473.rows
    GramData.Block028.half0473Geometry HalfCapacityData.lines half0473Plan = true :=
  (Bool.and_eq_true_iff.mp half0473_checked).2

private theorem half0474_checked : Entry.check
    ⟨GramData.Block028.half0474, GramData.Block028.half0474Geometry, half0474, half0474Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0474_check : check GramData.Block028.half0474 GramData.Block028.half0474Geometry half0474 = true :=
  (Bool.and_eq_true_iff.mp half0474_checked).1
theorem half0474_plan_check : HalfRowSemantics.check GramData.Block028.half0474.rows
    GramData.Block028.half0474Geometry HalfCapacityData.lines half0474Plan = true :=
  (Bool.and_eq_true_iff.mp half0474_checked).2

private theorem half0475_checked : Entry.check
    ⟨GramData.Block028.half0475, GramData.Block028.half0475Geometry, half0475, half0475Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0475_check : check GramData.Block028.half0475 GramData.Block028.half0475Geometry half0475 = true :=
  (Bool.and_eq_true_iff.mp half0475_checked).1
theorem half0475_plan_check : HalfRowSemantics.check GramData.Block028.half0475.rows
    GramData.Block028.half0475Geometry HalfCapacityData.lines half0475Plan = true :=
  (Bool.and_eq_true_iff.mp half0475_checked).2

private theorem half0476_checked : Entry.check
    ⟨GramData.Block028.half0476, GramData.Block028.half0476Geometry, half0476, half0476Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0476_check : check GramData.Block028.half0476 GramData.Block028.half0476Geometry half0476 = true :=
  (Bool.and_eq_true_iff.mp half0476_checked).1
theorem half0476_plan_check : HalfRowSemantics.check GramData.Block028.half0476.rows
    GramData.Block028.half0476Geometry HalfCapacityData.lines half0476Plan = true :=
  (Bool.and_eq_true_iff.mp half0476_checked).2

private theorem half0477_checked : Entry.check
    ⟨GramData.Block028.half0477, GramData.Block028.half0477Geometry, half0477, half0477Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0477_check : check GramData.Block028.half0477 GramData.Block028.half0477Geometry half0477 = true :=
  (Bool.and_eq_true_iff.mp half0477_checked).1
theorem half0477_plan_check : HalfRowSemantics.check GramData.Block028.half0477.rows
    GramData.Block028.half0477Geometry HalfCapacityData.lines half0477Plan = true :=
  (Bool.and_eq_true_iff.mp half0477_checked).2

private theorem half0478_checked : Entry.check
    ⟨GramData.Block028.half0478, GramData.Block028.half0478Geometry, half0478, half0478Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0478_check : check GramData.Block028.half0478 GramData.Block028.half0478Geometry half0478 = true :=
  (Bool.and_eq_true_iff.mp half0478_checked).1
theorem half0478_plan_check : HalfRowSemantics.check GramData.Block028.half0478.rows
    GramData.Block028.half0478Geometry HalfCapacityData.lines half0478Plan = true :=
  (Bool.and_eq_true_iff.mp half0478_checked).2

private theorem half0479_checked : Entry.check
    ⟨GramData.Block028.half0479, GramData.Block028.half0479Geometry, half0479, half0479Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0479_check : check GramData.Block028.half0479 GramData.Block028.half0479Geometry half0479 = true :=
  (Bool.and_eq_true_iff.mp half0479_checked).1
theorem half0479_plan_check : HalfRowSemantics.check GramData.Block028.half0479.rows
    GramData.Block028.half0479Geometry HalfCapacityData.lines half0479Plan = true :=
  (Bool.and_eq_true_iff.mp half0479_checked).2

private theorem half0480_checked : Entry.check
    ⟨GramData.Block028.half0480, GramData.Block028.half0480Geometry, half0480, half0480Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0480_check : check GramData.Block028.half0480 GramData.Block028.half0480Geometry half0480 = true :=
  (Bool.and_eq_true_iff.mp half0480_checked).1
theorem half0480_plan_check : HalfRowSemantics.check GramData.Block028.half0480.rows
    GramData.Block028.half0480Geometry HalfCapacityData.lines half0480Plan = true :=
  (Bool.and_eq_true_iff.mp half0480_checked).2

private theorem half0481_checked : Entry.check
    ⟨GramData.Block028.half0481, GramData.Block028.half0481Geometry, half0481, half0481Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0481_check : check GramData.Block028.half0481 GramData.Block028.half0481Geometry half0481 = true :=
  (Bool.and_eq_true_iff.mp half0481_checked).1
theorem half0481_plan_check : HalfRowSemantics.check GramData.Block028.half0481.rows
    GramData.Block028.half0481Geometry HalfCapacityData.lines half0481Plan = true :=
  (Bool.and_eq_true_iff.mp half0481_checked).2

private theorem half0482_checked : Entry.check
    ⟨GramData.Block028.half0482, GramData.Block028.half0482Geometry, half0482, half0482Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0482_check : check GramData.Block028.half0482 GramData.Block028.half0482Geometry half0482 = true :=
  (Bool.and_eq_true_iff.mp half0482_checked).1
theorem half0482_plan_check : HalfRowSemantics.check GramData.Block028.half0482.rows
    GramData.Block028.half0482Geometry HalfCapacityData.lines half0482Plan = true :=
  (Bool.and_eq_true_iff.mp half0482_checked).2

private theorem half0483_checked : Entry.check
    ⟨GramData.Block028.half0483, GramData.Block028.half0483Geometry, half0483, half0483Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0483_check : check GramData.Block028.half0483 GramData.Block028.half0483Geometry half0483 = true :=
  (Bool.and_eq_true_iff.mp half0483_checked).1
theorem half0483_plan_check : HalfRowSemantics.check GramData.Block028.half0483.rows
    GramData.Block028.half0483Geometry HalfCapacityData.lines half0483Plan = true :=
  (Bool.and_eq_true_iff.mp half0483_checked).2

private theorem half0484_checked : Entry.check
    ⟨GramData.Block028.half0484, GramData.Block028.half0484Geometry, half0484, half0484Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0484_check : check GramData.Block028.half0484 GramData.Block028.half0484Geometry half0484 = true :=
  (Bool.and_eq_true_iff.mp half0484_checked).1
theorem half0484_plan_check : HalfRowSemantics.check GramData.Block028.half0484.rows
    GramData.Block028.half0484Geometry HalfCapacityData.lines half0484Plan = true :=
  (Bool.and_eq_true_iff.mp half0484_checked).2

private theorem half0485_checked : Entry.check
    ⟨GramData.Block028.half0485, GramData.Block028.half0485Geometry, half0485, half0485Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0485_check : check GramData.Block028.half0485 GramData.Block028.half0485Geometry half0485 = true :=
  (Bool.and_eq_true_iff.mp half0485_checked).1
theorem half0485_plan_check : HalfRowSemantics.check GramData.Block028.half0485.rows
    GramData.Block028.half0485Geometry HalfCapacityData.lines half0485Plan = true :=
  (Bool.and_eq_true_iff.mp half0485_checked).2

private theorem half0486_checked : Entry.check
    ⟨GramData.Block028.half0486, GramData.Block028.half0486Geometry, half0486, half0486Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0486_check : check GramData.Block028.half0486 GramData.Block028.half0486Geometry half0486 = true :=
  (Bool.and_eq_true_iff.mp half0486_checked).1
theorem half0486_plan_check : HalfRowSemantics.check GramData.Block028.half0486.rows
    GramData.Block028.half0486Geometry HalfCapacityData.lines half0486Plan = true :=
  (Bool.and_eq_true_iff.mp half0486_checked).2

private theorem half0487_checked : Entry.check
    ⟨GramData.Block028.half0487, GramData.Block028.half0487Geometry, half0487, half0487Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0487_check : check GramData.Block028.half0487 GramData.Block028.half0487Geometry half0487 = true :=
  (Bool.and_eq_true_iff.mp half0487_checked).1
theorem half0487_plan_check : HalfRowSemantics.check GramData.Block028.half0487.rows
    GramData.Block028.half0487Geometry HalfCapacityData.lines half0487Plan = true :=
  (Bool.and_eq_true_iff.mp half0487_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block028
