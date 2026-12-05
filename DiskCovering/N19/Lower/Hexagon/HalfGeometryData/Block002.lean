module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block002
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block002
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block002
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 -1k12fu 1 -g8ttoz 1 -33k8cj 1 @8,1 7wiu3 @4,1 1jj5wq 0 28e195 -53zb1f 1 fq8fwk 1 -eypl0t 1 71hxej @i,3 33k8ci @i,2 1 1k12ft @m,3 \
@4,1 @m,1 mzlxb 2fv3at -ip8p4 1 gj2w74 @m,5 @18,c @m,2 @18,8 @m,m -fdkc4m 1 6366q0 @1y,5 @4,1 v9hke @4,1 2zlydj 0 1mxba2 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 \
-6366q1 @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r -fvqfcm 1 4m3qwy @1u,6 d3ece @4,1 1ijikh 0 1a52zq 11dth3 1 gi76co @18,9 @q,2 -4m3qwz @m,3 @4,1 @m,3 @1u,c \
@m,i @3o,4 @1y,4 @4,1 i6381 @4,1 1h2ft3 0 1nnqhj @3o,8 @14,4 @32,4 @m,2 @4,1 @m,3 -7ytnij 1 ehqak8 @m,t @3o,b 2ekgjw @3o,l @m,1 @3o,l @m,9"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0038 : Certificate := decoded.getD 0 defaultCertificate
def half0038Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0039 : Certificate := decoded.getD 1 defaultCertificate
def half0039Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0040 : Certificate := decoded.getD 2 defaultCertificate
def half0040Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0041 : Certificate := decoded.getD 3 defaultCertificate
def half0041Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0045 : Certificate := decoded.getD 4 defaultCertificate
def half0045Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0046 : Certificate := decoded.getD 5 defaultCertificate
def half0046Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0047 : Certificate := decoded.getD 6 defaultCertificate
def half0047Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0048 : Certificate := decoded.getD 7 defaultCertificate
def half0048Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0049 : Certificate := decoded.getD 8 defaultCertificate
def half0049Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0050 : Certificate := decoded.getD 9 defaultCertificate
def half0050Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0051 : Certificate := decoded.getD 10 defaultCertificate
def half0051Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0052 : Certificate := decoded.getD 11 defaultCertificate
def half0052Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0053 : Certificate := decoded.getD 12 defaultCertificate
def half0053Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0054 : Certificate := decoded.getD 13 defaultCertificate
def half0054Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0055 : Certificate := decoded.getD 14 defaultCertificate
def half0055Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0056 : Certificate := decoded.getD 15 defaultCertificate
def half0056Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block002.half0038, GramData.Block002.half0038Geometry, half0038, half0038Plan⟩,
  ⟨GramData.Block002.half0039, GramData.Block002.half0039Geometry, half0039, half0039Plan⟩,
  ⟨GramData.Block002.half0040, GramData.Block002.half0040Geometry, half0040, half0040Plan⟩,
  ⟨GramData.Block002.half0041, GramData.Block002.half0041Geometry, half0041, half0041Plan⟩,
  ⟨GramData.Block002.half0045, GramData.Block002.half0045Geometry, half0045, half0045Plan⟩,
  ⟨GramData.Block002.half0046, GramData.Block002.half0046Geometry, half0046, half0046Plan⟩,
  ⟨GramData.Block002.half0047, GramData.Block002.half0047Geometry, half0047, half0047Plan⟩,
  ⟨GramData.Block002.half0048, GramData.Block002.half0048Geometry, half0048, half0048Plan⟩,
  ⟨GramData.Block002.half0049, GramData.Block002.half0049Geometry, half0049, half0049Plan⟩,
  ⟨GramData.Block002.half0050, GramData.Block002.half0050Geometry, half0050, half0050Plan⟩,
  ⟨GramData.Block002.half0051, GramData.Block002.half0051Geometry, half0051, half0051Plan⟩,
  ⟨GramData.Block002.half0052, GramData.Block002.half0052Geometry, half0052, half0052Plan⟩,
  ⟨GramData.Block002.half0053, GramData.Block002.half0053Geometry, half0053, half0053Plan⟩,
  ⟨GramData.Block002.half0054, GramData.Block002.half0054Geometry, half0054, half0054Plan⟩,
  ⟨GramData.Block002.half0055, GramData.Block002.half0055Geometry, half0055, half0055Plan⟩,
  ⟨GramData.Block002.half0056, GramData.Block002.half0056Geometry, half0056, half0056Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0038_checked : Entry.check
    ⟨GramData.Block002.half0038, GramData.Block002.half0038Geometry, half0038, half0038Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0038_check : check GramData.Block002.half0038 GramData.Block002.half0038Geometry half0038 = true :=
  (Bool.and_eq_true_iff.mp half0038_checked).1
theorem half0038_plan_check : HalfRowSemantics.check GramData.Block002.half0038.rows
    GramData.Block002.half0038Geometry HalfCapacityData.lines half0038Plan = true :=
  (Bool.and_eq_true_iff.mp half0038_checked).2

private theorem half0039_checked : Entry.check
    ⟨GramData.Block002.half0039, GramData.Block002.half0039Geometry, half0039, half0039Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0039_check : check GramData.Block002.half0039 GramData.Block002.half0039Geometry half0039 = true :=
  (Bool.and_eq_true_iff.mp half0039_checked).1
theorem half0039_plan_check : HalfRowSemantics.check GramData.Block002.half0039.rows
    GramData.Block002.half0039Geometry HalfCapacityData.lines half0039Plan = true :=
  (Bool.and_eq_true_iff.mp half0039_checked).2

private theorem half0040_checked : Entry.check
    ⟨GramData.Block002.half0040, GramData.Block002.half0040Geometry, half0040, half0040Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0040_check : check GramData.Block002.half0040 GramData.Block002.half0040Geometry half0040 = true :=
  (Bool.and_eq_true_iff.mp half0040_checked).1
theorem half0040_plan_check : HalfRowSemantics.check GramData.Block002.half0040.rows
    GramData.Block002.half0040Geometry HalfCapacityData.lines half0040Plan = true :=
  (Bool.and_eq_true_iff.mp half0040_checked).2

private theorem half0041_checked : Entry.check
    ⟨GramData.Block002.half0041, GramData.Block002.half0041Geometry, half0041, half0041Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0041_check : check GramData.Block002.half0041 GramData.Block002.half0041Geometry half0041 = true :=
  (Bool.and_eq_true_iff.mp half0041_checked).1
theorem half0041_plan_check : HalfRowSemantics.check GramData.Block002.half0041.rows
    GramData.Block002.half0041Geometry HalfCapacityData.lines half0041Plan = true :=
  (Bool.and_eq_true_iff.mp half0041_checked).2

private theorem half0045_checked : Entry.check
    ⟨GramData.Block002.half0045, GramData.Block002.half0045Geometry, half0045, half0045Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0045_check : check GramData.Block002.half0045 GramData.Block002.half0045Geometry half0045 = true :=
  (Bool.and_eq_true_iff.mp half0045_checked).1
theorem half0045_plan_check : HalfRowSemantics.check GramData.Block002.half0045.rows
    GramData.Block002.half0045Geometry HalfCapacityData.lines half0045Plan = true :=
  (Bool.and_eq_true_iff.mp half0045_checked).2

private theorem half0046_checked : Entry.check
    ⟨GramData.Block002.half0046, GramData.Block002.half0046Geometry, half0046, half0046Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0046_check : check GramData.Block002.half0046 GramData.Block002.half0046Geometry half0046 = true :=
  (Bool.and_eq_true_iff.mp half0046_checked).1
theorem half0046_plan_check : HalfRowSemantics.check GramData.Block002.half0046.rows
    GramData.Block002.half0046Geometry HalfCapacityData.lines half0046Plan = true :=
  (Bool.and_eq_true_iff.mp half0046_checked).2

private theorem half0047_checked : Entry.check
    ⟨GramData.Block002.half0047, GramData.Block002.half0047Geometry, half0047, half0047Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0047_check : check GramData.Block002.half0047 GramData.Block002.half0047Geometry half0047 = true :=
  (Bool.and_eq_true_iff.mp half0047_checked).1
theorem half0047_plan_check : HalfRowSemantics.check GramData.Block002.half0047.rows
    GramData.Block002.half0047Geometry HalfCapacityData.lines half0047Plan = true :=
  (Bool.and_eq_true_iff.mp half0047_checked).2

private theorem half0048_checked : Entry.check
    ⟨GramData.Block002.half0048, GramData.Block002.half0048Geometry, half0048, half0048Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0048_check : check GramData.Block002.half0048 GramData.Block002.half0048Geometry half0048 = true :=
  (Bool.and_eq_true_iff.mp half0048_checked).1
theorem half0048_plan_check : HalfRowSemantics.check GramData.Block002.half0048.rows
    GramData.Block002.half0048Geometry HalfCapacityData.lines half0048Plan = true :=
  (Bool.and_eq_true_iff.mp half0048_checked).2

private theorem half0049_checked : Entry.check
    ⟨GramData.Block002.half0049, GramData.Block002.half0049Geometry, half0049, half0049Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0049_check : check GramData.Block002.half0049 GramData.Block002.half0049Geometry half0049 = true :=
  (Bool.and_eq_true_iff.mp half0049_checked).1
theorem half0049_plan_check : HalfRowSemantics.check GramData.Block002.half0049.rows
    GramData.Block002.half0049Geometry HalfCapacityData.lines half0049Plan = true :=
  (Bool.and_eq_true_iff.mp half0049_checked).2

private theorem half0050_checked : Entry.check
    ⟨GramData.Block002.half0050, GramData.Block002.half0050Geometry, half0050, half0050Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0050_check : check GramData.Block002.half0050 GramData.Block002.half0050Geometry half0050 = true :=
  (Bool.and_eq_true_iff.mp half0050_checked).1
theorem half0050_plan_check : HalfRowSemantics.check GramData.Block002.half0050.rows
    GramData.Block002.half0050Geometry HalfCapacityData.lines half0050Plan = true :=
  (Bool.and_eq_true_iff.mp half0050_checked).2

private theorem half0051_checked : Entry.check
    ⟨GramData.Block002.half0051, GramData.Block002.half0051Geometry, half0051, half0051Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0051_check : check GramData.Block002.half0051 GramData.Block002.half0051Geometry half0051 = true :=
  (Bool.and_eq_true_iff.mp half0051_checked).1
theorem half0051_plan_check : HalfRowSemantics.check GramData.Block002.half0051.rows
    GramData.Block002.half0051Geometry HalfCapacityData.lines half0051Plan = true :=
  (Bool.and_eq_true_iff.mp half0051_checked).2

private theorem half0052_checked : Entry.check
    ⟨GramData.Block002.half0052, GramData.Block002.half0052Geometry, half0052, half0052Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0052_check : check GramData.Block002.half0052 GramData.Block002.half0052Geometry half0052 = true :=
  (Bool.and_eq_true_iff.mp half0052_checked).1
theorem half0052_plan_check : HalfRowSemantics.check GramData.Block002.half0052.rows
    GramData.Block002.half0052Geometry HalfCapacityData.lines half0052Plan = true :=
  (Bool.and_eq_true_iff.mp half0052_checked).2

private theorem half0053_checked : Entry.check
    ⟨GramData.Block002.half0053, GramData.Block002.half0053Geometry, half0053, half0053Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0053_check : check GramData.Block002.half0053 GramData.Block002.half0053Geometry half0053 = true :=
  (Bool.and_eq_true_iff.mp half0053_checked).1
theorem half0053_plan_check : HalfRowSemantics.check GramData.Block002.half0053.rows
    GramData.Block002.half0053Geometry HalfCapacityData.lines half0053Plan = true :=
  (Bool.and_eq_true_iff.mp half0053_checked).2

private theorem half0054_checked : Entry.check
    ⟨GramData.Block002.half0054, GramData.Block002.half0054Geometry, half0054, half0054Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0054_check : check GramData.Block002.half0054 GramData.Block002.half0054Geometry half0054 = true :=
  (Bool.and_eq_true_iff.mp half0054_checked).1
theorem half0054_plan_check : HalfRowSemantics.check GramData.Block002.half0054.rows
    GramData.Block002.half0054Geometry HalfCapacityData.lines half0054Plan = true :=
  (Bool.and_eq_true_iff.mp half0054_checked).2

private theorem half0055_checked : Entry.check
    ⟨GramData.Block002.half0055, GramData.Block002.half0055Geometry, half0055, half0055Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0055_check : check GramData.Block002.half0055 GramData.Block002.half0055Geometry half0055 = true :=
  (Bool.and_eq_true_iff.mp half0055_checked).1
theorem half0055_plan_check : HalfRowSemantics.check GramData.Block002.half0055.rows
    GramData.Block002.half0055Geometry HalfCapacityData.lines half0055Plan = true :=
  (Bool.and_eq_true_iff.mp half0055_checked).2

private theorem half0056_checked : Entry.check
    ⟨GramData.Block002.half0056, GramData.Block002.half0056Geometry, half0056, half0056Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0056_check : check GramData.Block002.half0056 GramData.Block002.half0056Geometry half0056 = true :=
  (Bool.and_eq_true_iff.mp half0056_checked).1
theorem half0056_plan_check : HalfRowSemantics.check GramData.Block002.half0056.rows
    GramData.Block002.half0056Geometry HalfCapacityData.lines half0056Plan = true :=
  (Bool.and_eq_true_iff.mp half0056_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block002
