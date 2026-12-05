module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block004
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block004
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block004
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gjdgxt 2 -1 2 -g8ttoz 1 -33k8cj 1 @8,1 ajn8v @4,1 33k8ck 0 32oa8c -3lvkei 1 g51a6x 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 33k8ci @q,5 @m,2 -1 @m,1 \
i96re 3xq437 -ip8p4 1 gj2w74 @18,h @m,2 @1u,k @m,a -ggqcj1 1 1k12ft @1u,6 2n4et -1 1k12fv i96re 3vmvjh -22mbqq 1 geoglp @18,9 @q,2 -1k12fu @8,2 2n4et \
@4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 7wiu3 @4,1 1jj5wq mx32h 3t9t1x @3o,8 @14,4 @32,4 @m,2 @4,1 @m,3 -53zb1f 1 fq8fwk @m,r @5i,c 2yt1uz 2psxei @5i,k \
@m,2 @5i,k @m,a -fdkc4m 1 6366q0 @1y,5 @4,1 v9hke @4,1 2zlydj 0 3drond 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 -6366q1 @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,5"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0073 : Certificate := decoded.getD 0 defaultCertificate
def half0073Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0074 : Certificate := decoded.getD 1 defaultCertificate
def half0074Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0075 : Certificate := decoded.getD 2 defaultCertificate
def half0075Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0076 : Certificate := decoded.getD 3 defaultCertificate
def half0076Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0077 : Certificate := decoded.getD 4 defaultCertificate
def half0077Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0078 : Certificate := decoded.getD 5 defaultCertificate
def half0078Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0079 : Certificate := decoded.getD 6 defaultCertificate
def half0079Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0080 : Certificate := decoded.getD 7 defaultCertificate
def half0080Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0081 : Certificate := decoded.getD 8 defaultCertificate
def half0081Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0082 : Certificate := decoded.getD 9 defaultCertificate
def half0082Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0083 : Certificate := decoded.getD 10 defaultCertificate
def half0083Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0084 : Certificate := decoded.getD 11 defaultCertificate
def half0084Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0085 : Certificate := decoded.getD 12 defaultCertificate
def half0085Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0086 : Certificate := decoded.getD 13 defaultCertificate
def half0086Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0087 : Certificate := decoded.getD 14 defaultCertificate
def half0087Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0088 : Certificate := decoded.getD 15 defaultCertificate
def half0088Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block004.half0073, GramData.Block004.half0073Geometry, half0073, half0073Plan⟩,
  ⟨GramData.Block004.half0074, GramData.Block004.half0074Geometry, half0074, half0074Plan⟩,
  ⟨GramData.Block004.half0075, GramData.Block004.half0075Geometry, half0075, half0075Plan⟩,
  ⟨GramData.Block004.half0076, GramData.Block004.half0076Geometry, half0076, half0076Plan⟩,
  ⟨GramData.Block004.half0077, GramData.Block004.half0077Geometry, half0077, half0077Plan⟩,
  ⟨GramData.Block004.half0078, GramData.Block004.half0078Geometry, half0078, half0078Plan⟩,
  ⟨GramData.Block004.half0079, GramData.Block004.half0079Geometry, half0079, half0079Plan⟩,
  ⟨GramData.Block004.half0080, GramData.Block004.half0080Geometry, half0080, half0080Plan⟩,
  ⟨GramData.Block004.half0081, GramData.Block004.half0081Geometry, half0081, half0081Plan⟩,
  ⟨GramData.Block004.half0082, GramData.Block004.half0082Geometry, half0082, half0082Plan⟩,
  ⟨GramData.Block004.half0083, GramData.Block004.half0083Geometry, half0083, half0083Plan⟩,
  ⟨GramData.Block004.half0084, GramData.Block004.half0084Geometry, half0084, half0084Plan⟩,
  ⟨GramData.Block004.half0085, GramData.Block004.half0085Geometry, half0085, half0085Plan⟩,
  ⟨GramData.Block004.half0086, GramData.Block004.half0086Geometry, half0086, half0086Plan⟩,
  ⟨GramData.Block004.half0087, GramData.Block004.half0087Geometry, half0087, half0087Plan⟩,
  ⟨GramData.Block004.half0088, GramData.Block004.half0088Geometry, half0088, half0088Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0073_checked : Entry.check
    ⟨GramData.Block004.half0073, GramData.Block004.half0073Geometry, half0073, half0073Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0073_check : check GramData.Block004.half0073 GramData.Block004.half0073Geometry half0073 = true :=
  (Bool.and_eq_true_iff.mp half0073_checked).1
theorem half0073_plan_check : HalfRowSemantics.check GramData.Block004.half0073.rows
    GramData.Block004.half0073Geometry HalfCapacityData.lines half0073Plan = true :=
  (Bool.and_eq_true_iff.mp half0073_checked).2

private theorem half0074_checked : Entry.check
    ⟨GramData.Block004.half0074, GramData.Block004.half0074Geometry, half0074, half0074Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0074_check : check GramData.Block004.half0074 GramData.Block004.half0074Geometry half0074 = true :=
  (Bool.and_eq_true_iff.mp half0074_checked).1
theorem half0074_plan_check : HalfRowSemantics.check GramData.Block004.half0074.rows
    GramData.Block004.half0074Geometry HalfCapacityData.lines half0074Plan = true :=
  (Bool.and_eq_true_iff.mp half0074_checked).2

private theorem half0075_checked : Entry.check
    ⟨GramData.Block004.half0075, GramData.Block004.half0075Geometry, half0075, half0075Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0075_check : check GramData.Block004.half0075 GramData.Block004.half0075Geometry half0075 = true :=
  (Bool.and_eq_true_iff.mp half0075_checked).1
theorem half0075_plan_check : HalfRowSemantics.check GramData.Block004.half0075.rows
    GramData.Block004.half0075Geometry HalfCapacityData.lines half0075Plan = true :=
  (Bool.and_eq_true_iff.mp half0075_checked).2

private theorem half0076_checked : Entry.check
    ⟨GramData.Block004.half0076, GramData.Block004.half0076Geometry, half0076, half0076Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0076_check : check GramData.Block004.half0076 GramData.Block004.half0076Geometry half0076 = true :=
  (Bool.and_eq_true_iff.mp half0076_checked).1
theorem half0076_plan_check : HalfRowSemantics.check GramData.Block004.half0076.rows
    GramData.Block004.half0076Geometry HalfCapacityData.lines half0076Plan = true :=
  (Bool.and_eq_true_iff.mp half0076_checked).2

private theorem half0077_checked : Entry.check
    ⟨GramData.Block004.half0077, GramData.Block004.half0077Geometry, half0077, half0077Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0077_check : check GramData.Block004.half0077 GramData.Block004.half0077Geometry half0077 = true :=
  (Bool.and_eq_true_iff.mp half0077_checked).1
theorem half0077_plan_check : HalfRowSemantics.check GramData.Block004.half0077.rows
    GramData.Block004.half0077Geometry HalfCapacityData.lines half0077Plan = true :=
  (Bool.and_eq_true_iff.mp half0077_checked).2

private theorem half0078_checked : Entry.check
    ⟨GramData.Block004.half0078, GramData.Block004.half0078Geometry, half0078, half0078Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0078_check : check GramData.Block004.half0078 GramData.Block004.half0078Geometry half0078 = true :=
  (Bool.and_eq_true_iff.mp half0078_checked).1
theorem half0078_plan_check : HalfRowSemantics.check GramData.Block004.half0078.rows
    GramData.Block004.half0078Geometry HalfCapacityData.lines half0078Plan = true :=
  (Bool.and_eq_true_iff.mp half0078_checked).2

private theorem half0079_checked : Entry.check
    ⟨GramData.Block004.half0079, GramData.Block004.half0079Geometry, half0079, half0079Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0079_check : check GramData.Block004.half0079 GramData.Block004.half0079Geometry half0079 = true :=
  (Bool.and_eq_true_iff.mp half0079_checked).1
theorem half0079_plan_check : HalfRowSemantics.check GramData.Block004.half0079.rows
    GramData.Block004.half0079Geometry HalfCapacityData.lines half0079Plan = true :=
  (Bool.and_eq_true_iff.mp half0079_checked).2

private theorem half0080_checked : Entry.check
    ⟨GramData.Block004.half0080, GramData.Block004.half0080Geometry, half0080, half0080Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0080_check : check GramData.Block004.half0080 GramData.Block004.half0080Geometry half0080 = true :=
  (Bool.and_eq_true_iff.mp half0080_checked).1
theorem half0080_plan_check : HalfRowSemantics.check GramData.Block004.half0080.rows
    GramData.Block004.half0080Geometry HalfCapacityData.lines half0080Plan = true :=
  (Bool.and_eq_true_iff.mp half0080_checked).2

private theorem half0081_checked : Entry.check
    ⟨GramData.Block004.half0081, GramData.Block004.half0081Geometry, half0081, half0081Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0081_check : check GramData.Block004.half0081 GramData.Block004.half0081Geometry half0081 = true :=
  (Bool.and_eq_true_iff.mp half0081_checked).1
theorem half0081_plan_check : HalfRowSemantics.check GramData.Block004.half0081.rows
    GramData.Block004.half0081Geometry HalfCapacityData.lines half0081Plan = true :=
  (Bool.and_eq_true_iff.mp half0081_checked).2

private theorem half0082_checked : Entry.check
    ⟨GramData.Block004.half0082, GramData.Block004.half0082Geometry, half0082, half0082Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0082_check : check GramData.Block004.half0082 GramData.Block004.half0082Geometry half0082 = true :=
  (Bool.and_eq_true_iff.mp half0082_checked).1
theorem half0082_plan_check : HalfRowSemantics.check GramData.Block004.half0082.rows
    GramData.Block004.half0082Geometry HalfCapacityData.lines half0082Plan = true :=
  (Bool.and_eq_true_iff.mp half0082_checked).2

private theorem half0083_checked : Entry.check
    ⟨GramData.Block004.half0083, GramData.Block004.half0083Geometry, half0083, half0083Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0083_check : check GramData.Block004.half0083 GramData.Block004.half0083Geometry half0083 = true :=
  (Bool.and_eq_true_iff.mp half0083_checked).1
theorem half0083_plan_check : HalfRowSemantics.check GramData.Block004.half0083.rows
    GramData.Block004.half0083Geometry HalfCapacityData.lines half0083Plan = true :=
  (Bool.and_eq_true_iff.mp half0083_checked).2

private theorem half0084_checked : Entry.check
    ⟨GramData.Block004.half0084, GramData.Block004.half0084Geometry, half0084, half0084Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0084_check : check GramData.Block004.half0084 GramData.Block004.half0084Geometry half0084 = true :=
  (Bool.and_eq_true_iff.mp half0084_checked).1
theorem half0084_plan_check : HalfRowSemantics.check GramData.Block004.half0084.rows
    GramData.Block004.half0084Geometry HalfCapacityData.lines half0084Plan = true :=
  (Bool.and_eq_true_iff.mp half0084_checked).2

private theorem half0085_checked : Entry.check
    ⟨GramData.Block004.half0085, GramData.Block004.half0085Geometry, half0085, half0085Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0085_check : check GramData.Block004.half0085 GramData.Block004.half0085Geometry half0085 = true :=
  (Bool.and_eq_true_iff.mp half0085_checked).1
theorem half0085_plan_check : HalfRowSemantics.check GramData.Block004.half0085.rows
    GramData.Block004.half0085Geometry HalfCapacityData.lines half0085Plan = true :=
  (Bool.and_eq_true_iff.mp half0085_checked).2

private theorem half0086_checked : Entry.check
    ⟨GramData.Block004.half0086, GramData.Block004.half0086Geometry, half0086, half0086Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0086_check : check GramData.Block004.half0086 GramData.Block004.half0086Geometry half0086 = true :=
  (Bool.and_eq_true_iff.mp half0086_checked).1
theorem half0086_plan_check : HalfRowSemantics.check GramData.Block004.half0086.rows
    GramData.Block004.half0086Geometry HalfCapacityData.lines half0086Plan = true :=
  (Bool.and_eq_true_iff.mp half0086_checked).2

private theorem half0087_checked : Entry.check
    ⟨GramData.Block004.half0087, GramData.Block004.half0087Geometry, half0087, half0087Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0087_check : check GramData.Block004.half0087 GramData.Block004.half0087Geometry half0087 = true :=
  (Bool.and_eq_true_iff.mp half0087_checked).1
theorem half0087_plan_check : HalfRowSemantics.check GramData.Block004.half0087.rows
    GramData.Block004.half0087Geometry HalfCapacityData.lines half0087Plan = true :=
  (Bool.and_eq_true_iff.mp half0087_checked).2

private theorem half0088_checked : Entry.check
    ⟨GramData.Block004.half0088, GramData.Block004.half0088Geometry, half0088, half0088Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0088_check : check GramData.Block004.half0088 GramData.Block004.half0088Geometry half0088 = true :=
  (Bool.and_eq_true_iff.mp half0088_checked).1
theorem half0088_plan_check : HalfRowSemantics.check GramData.Block004.half0088.rows
    GramData.Block004.half0088Geometry HalfCapacityData.lines half0088Plan = true :=
  (Bool.and_eq_true_iff.mp half0088_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block004
