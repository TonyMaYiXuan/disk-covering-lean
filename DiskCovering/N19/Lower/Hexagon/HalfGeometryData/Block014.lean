module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block014
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block014
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block014
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gjdgxt 2 -1 2 -g8ttoz 1 -33k8cj 1 @8,1 ajn8v @4,1 33k8ck 0 32dktc -3lvkei 1 g51a6x 1 -eypl0t 1 71hxej 1 -fdkc4m 1 6366q0 1 @m,2 33k8ci @4,2 \
v9hke @4,1 2zlydj 0 3cn20y 2l4xlt 1 gc1l78 @m,5 @14,4 @q,2 -6366q1 @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r -ggqcj1 1 1k12ft @2c,2 @2k,3 @4,1 2n4et -1 1k12fv \
0 2zs6oy -22mbqq 1 geoglp @m,5 @i,4 @q,2 -1k12fu @8,2 2n4et @4,1 @m,3 @32,8 @m,m @3k,4 @1y,4 @4,1 7wiu3 @4,1 1jj5wq 0 32oa8c -ip8p4 1 gj2w74 @2g,7 @14,2 \
@36,4 @m,2 @4,1 @m,3 -53zb1f 1 fq8fwk @m,t @3o,a i96re 3vmvjh @3o,k @m,2 @3o,k @m,a @3o,c mx32h 3t9t1x @3o,k @m,2 @3o,k @m,a"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0245 : Certificate := decoded.getD 0 defaultCertificate
def half0245Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0246 : Certificate := decoded.getD 1 defaultCertificate
def half0246Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0247 : Certificate := decoded.getD 2 defaultCertificate
def half0247Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0248 : Certificate := decoded.getD 3 defaultCertificate
def half0248Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0249 : Certificate := decoded.getD 4 defaultCertificate
def half0249Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0250 : Certificate := decoded.getD 5 defaultCertificate
def half0250Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0251 : Certificate := decoded.getD 6 defaultCertificate
def half0251Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0252 : Certificate := decoded.getD 7 defaultCertificate
def half0252Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0253 : Certificate := decoded.getD 8 defaultCertificate
def half0253Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0254 : Certificate := decoded.getD 9 defaultCertificate
def half0254Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0255 : Certificate := decoded.getD 10 defaultCertificate
def half0255Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0256 : Certificate := decoded.getD 11 defaultCertificate
def half0256Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0257 : Certificate := decoded.getD 12 defaultCertificate
def half0257Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0258 : Certificate := decoded.getD 13 defaultCertificate
def half0258Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0259 : Certificate := decoded.getD 14 defaultCertificate
def half0259Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0260 : Certificate := decoded.getD 15 defaultCertificate
def half0260Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block014.half0245, GramData.Block014.half0245Geometry, half0245, half0245Plan⟩,
  ⟨GramData.Block014.half0246, GramData.Block014.half0246Geometry, half0246, half0246Plan⟩,
  ⟨GramData.Block014.half0247, GramData.Block014.half0247Geometry, half0247, half0247Plan⟩,
  ⟨GramData.Block014.half0248, GramData.Block014.half0248Geometry, half0248, half0248Plan⟩,
  ⟨GramData.Block014.half0249, GramData.Block014.half0249Geometry, half0249, half0249Plan⟩,
  ⟨GramData.Block014.half0250, GramData.Block014.half0250Geometry, half0250, half0250Plan⟩,
  ⟨GramData.Block014.half0251, GramData.Block014.half0251Geometry, half0251, half0251Plan⟩,
  ⟨GramData.Block014.half0252, GramData.Block014.half0252Geometry, half0252, half0252Plan⟩,
  ⟨GramData.Block014.half0253, GramData.Block014.half0253Geometry, half0253, half0253Plan⟩,
  ⟨GramData.Block014.half0254, GramData.Block014.half0254Geometry, half0254, half0254Plan⟩,
  ⟨GramData.Block014.half0255, GramData.Block014.half0255Geometry, half0255, half0255Plan⟩,
  ⟨GramData.Block014.half0256, GramData.Block014.half0256Geometry, half0256, half0256Plan⟩,
  ⟨GramData.Block014.half0257, GramData.Block014.half0257Geometry, half0257, half0257Plan⟩,
  ⟨GramData.Block014.half0258, GramData.Block014.half0258Geometry, half0258, half0258Plan⟩,
  ⟨GramData.Block014.half0259, GramData.Block014.half0259Geometry, half0259, half0259Plan⟩,
  ⟨GramData.Block014.half0260, GramData.Block014.half0260Geometry, half0260, half0260Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0245_checked : Entry.check
    ⟨GramData.Block014.half0245, GramData.Block014.half0245Geometry, half0245, half0245Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0245_check : check GramData.Block014.half0245 GramData.Block014.half0245Geometry half0245 = true :=
  (Bool.and_eq_true_iff.mp half0245_checked).1
theorem half0245_plan_check : HalfRowSemantics.check GramData.Block014.half0245.rows
    GramData.Block014.half0245Geometry HalfCapacityData.lines half0245Plan = true :=
  (Bool.and_eq_true_iff.mp half0245_checked).2

private theorem half0246_checked : Entry.check
    ⟨GramData.Block014.half0246, GramData.Block014.half0246Geometry, half0246, half0246Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0246_check : check GramData.Block014.half0246 GramData.Block014.half0246Geometry half0246 = true :=
  (Bool.and_eq_true_iff.mp half0246_checked).1
theorem half0246_plan_check : HalfRowSemantics.check GramData.Block014.half0246.rows
    GramData.Block014.half0246Geometry HalfCapacityData.lines half0246Plan = true :=
  (Bool.and_eq_true_iff.mp half0246_checked).2

private theorem half0247_checked : Entry.check
    ⟨GramData.Block014.half0247, GramData.Block014.half0247Geometry, half0247, half0247Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0247_check : check GramData.Block014.half0247 GramData.Block014.half0247Geometry half0247 = true :=
  (Bool.and_eq_true_iff.mp half0247_checked).1
theorem half0247_plan_check : HalfRowSemantics.check GramData.Block014.half0247.rows
    GramData.Block014.half0247Geometry HalfCapacityData.lines half0247Plan = true :=
  (Bool.and_eq_true_iff.mp half0247_checked).2

private theorem half0248_checked : Entry.check
    ⟨GramData.Block014.half0248, GramData.Block014.half0248Geometry, half0248, half0248Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0248_check : check GramData.Block014.half0248 GramData.Block014.half0248Geometry half0248 = true :=
  (Bool.and_eq_true_iff.mp half0248_checked).1
theorem half0248_plan_check : HalfRowSemantics.check GramData.Block014.half0248.rows
    GramData.Block014.half0248Geometry HalfCapacityData.lines half0248Plan = true :=
  (Bool.and_eq_true_iff.mp half0248_checked).2

private theorem half0249_checked : Entry.check
    ⟨GramData.Block014.half0249, GramData.Block014.half0249Geometry, half0249, half0249Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0249_check : check GramData.Block014.half0249 GramData.Block014.half0249Geometry half0249 = true :=
  (Bool.and_eq_true_iff.mp half0249_checked).1
theorem half0249_plan_check : HalfRowSemantics.check GramData.Block014.half0249.rows
    GramData.Block014.half0249Geometry HalfCapacityData.lines half0249Plan = true :=
  (Bool.and_eq_true_iff.mp half0249_checked).2

private theorem half0250_checked : Entry.check
    ⟨GramData.Block014.half0250, GramData.Block014.half0250Geometry, half0250, half0250Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0250_check : check GramData.Block014.half0250 GramData.Block014.half0250Geometry half0250 = true :=
  (Bool.and_eq_true_iff.mp half0250_checked).1
theorem half0250_plan_check : HalfRowSemantics.check GramData.Block014.half0250.rows
    GramData.Block014.half0250Geometry HalfCapacityData.lines half0250Plan = true :=
  (Bool.and_eq_true_iff.mp half0250_checked).2

private theorem half0251_checked : Entry.check
    ⟨GramData.Block014.half0251, GramData.Block014.half0251Geometry, half0251, half0251Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0251_check : check GramData.Block014.half0251 GramData.Block014.half0251Geometry half0251 = true :=
  (Bool.and_eq_true_iff.mp half0251_checked).1
theorem half0251_plan_check : HalfRowSemantics.check GramData.Block014.half0251.rows
    GramData.Block014.half0251Geometry HalfCapacityData.lines half0251Plan = true :=
  (Bool.and_eq_true_iff.mp half0251_checked).2

private theorem half0252_checked : Entry.check
    ⟨GramData.Block014.half0252, GramData.Block014.half0252Geometry, half0252, half0252Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0252_check : check GramData.Block014.half0252 GramData.Block014.half0252Geometry half0252 = true :=
  (Bool.and_eq_true_iff.mp half0252_checked).1
theorem half0252_plan_check : HalfRowSemantics.check GramData.Block014.half0252.rows
    GramData.Block014.half0252Geometry HalfCapacityData.lines half0252Plan = true :=
  (Bool.and_eq_true_iff.mp half0252_checked).2

private theorem half0253_checked : Entry.check
    ⟨GramData.Block014.half0253, GramData.Block014.half0253Geometry, half0253, half0253Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0253_check : check GramData.Block014.half0253 GramData.Block014.half0253Geometry half0253 = true :=
  (Bool.and_eq_true_iff.mp half0253_checked).1
theorem half0253_plan_check : HalfRowSemantics.check GramData.Block014.half0253.rows
    GramData.Block014.half0253Geometry HalfCapacityData.lines half0253Plan = true :=
  (Bool.and_eq_true_iff.mp half0253_checked).2

private theorem half0254_checked : Entry.check
    ⟨GramData.Block014.half0254, GramData.Block014.half0254Geometry, half0254, half0254Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0254_check : check GramData.Block014.half0254 GramData.Block014.half0254Geometry half0254 = true :=
  (Bool.and_eq_true_iff.mp half0254_checked).1
theorem half0254_plan_check : HalfRowSemantics.check GramData.Block014.half0254.rows
    GramData.Block014.half0254Geometry HalfCapacityData.lines half0254Plan = true :=
  (Bool.and_eq_true_iff.mp half0254_checked).2

private theorem half0255_checked : Entry.check
    ⟨GramData.Block014.half0255, GramData.Block014.half0255Geometry, half0255, half0255Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0255_check : check GramData.Block014.half0255 GramData.Block014.half0255Geometry half0255 = true :=
  (Bool.and_eq_true_iff.mp half0255_checked).1
theorem half0255_plan_check : HalfRowSemantics.check GramData.Block014.half0255.rows
    GramData.Block014.half0255Geometry HalfCapacityData.lines half0255Plan = true :=
  (Bool.and_eq_true_iff.mp half0255_checked).2

private theorem half0256_checked : Entry.check
    ⟨GramData.Block014.half0256, GramData.Block014.half0256Geometry, half0256, half0256Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0256_check : check GramData.Block014.half0256 GramData.Block014.half0256Geometry half0256 = true :=
  (Bool.and_eq_true_iff.mp half0256_checked).1
theorem half0256_plan_check : HalfRowSemantics.check GramData.Block014.half0256.rows
    GramData.Block014.half0256Geometry HalfCapacityData.lines half0256Plan = true :=
  (Bool.and_eq_true_iff.mp half0256_checked).2

private theorem half0257_checked : Entry.check
    ⟨GramData.Block014.half0257, GramData.Block014.half0257Geometry, half0257, half0257Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0257_check : check GramData.Block014.half0257 GramData.Block014.half0257Geometry half0257 = true :=
  (Bool.and_eq_true_iff.mp half0257_checked).1
theorem half0257_plan_check : HalfRowSemantics.check GramData.Block014.half0257.rows
    GramData.Block014.half0257Geometry HalfCapacityData.lines half0257Plan = true :=
  (Bool.and_eq_true_iff.mp half0257_checked).2

private theorem half0258_checked : Entry.check
    ⟨GramData.Block014.half0258, GramData.Block014.half0258Geometry, half0258, half0258Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0258_check : check GramData.Block014.half0258 GramData.Block014.half0258Geometry half0258 = true :=
  (Bool.and_eq_true_iff.mp half0258_checked).1
theorem half0258_plan_check : HalfRowSemantics.check GramData.Block014.half0258.rows
    GramData.Block014.half0258Geometry HalfCapacityData.lines half0258Plan = true :=
  (Bool.and_eq_true_iff.mp half0258_checked).2

private theorem half0259_checked : Entry.check
    ⟨GramData.Block014.half0259, GramData.Block014.half0259Geometry, half0259, half0259Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0259_check : check GramData.Block014.half0259 GramData.Block014.half0259Geometry half0259 = true :=
  (Bool.and_eq_true_iff.mp half0259_checked).1
theorem half0259_plan_check : HalfRowSemantics.check GramData.Block014.half0259.rows
    GramData.Block014.half0259Geometry HalfCapacityData.lines half0259Plan = true :=
  (Bool.and_eq_true_iff.mp half0259_checked).2

private theorem half0260_checked : Entry.check
    ⟨GramData.Block014.half0260, GramData.Block014.half0260Geometry, half0260, half0260Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0260_check : check GramData.Block014.half0260 GramData.Block014.half0260Geometry half0260 = true :=
  (Bool.and_eq_true_iff.mp half0260_checked).1
theorem half0260_plan_check : HalfRowSemantics.check GramData.Block014.half0260.rows
    GramData.Block014.half0260Geometry HalfCapacityData.lines half0260Plan = true :=
  (Bool.and_eq_true_iff.mp half0260_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block014
