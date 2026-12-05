module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block000
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block000
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block000
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -c20bsk 1 bbk7xd 1 -fdkc4m 1 6366q0 @4,2 3bk0c3 @4,1 58e17e 0 1n0bgi 8f2ivb 1 e8gosr 1 -eypl0t 1 71hxej @i,3 -6366q1 1 @q,2 -bbk7xe @m,3 @4,1 \
@m,3 -9aneb6 1 dof7ge @m,r -g8ttoz 1 33k8ci 1 -gjdgxt 2 -1 2 @4,1 ajn8v -1 33k8ck 0 32dktc -ip8p4 1 gj2w74 @m,5 @i,4 @q,2 -33k8cj @8,2 ajn8v @4,1 @m,3 \
-3lvkei 1 g51a6x @m,r @3k,4 @1y,4 @4,1 v9hke @4,1 2zlydj 0 3cn20y 2l4xlt 1 gc1l78 @2g,7 @14,2 @36,4 @m,2 @4,1 @m,3 -6kg99v 1 f6eo01 @m,t @3o,b x8i55 \
@3o,l x8i55 @3o,l @m,9 -ggqcj1 1 1k12ft @1u,6 2n4et -1 1k12fv 0 n14b8 -22mbqq 1 geoglp @18,9 @q,2 -1k12fu @8,2 2n4et @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 \
@4,1 7wiu3 @4,1 1jj5wq 0 xjq95 @3o,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0003 : Certificate := decoded.getD 0 defaultCertificate
def half0003Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0004 : Certificate := decoded.getD 1 defaultCertificate
def half0004Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0005 : Certificate := decoded.getD 2 defaultCertificate
def half0005Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0009 : Certificate := decoded.getD 3 defaultCertificate
def half0009Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0010 : Certificate := decoded.getD 4 defaultCertificate
def half0010Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0011 : Certificate := decoded.getD 5 defaultCertificate
def half0011Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0012 : Certificate := decoded.getD 6 defaultCertificate
def half0012Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0013 : Certificate := decoded.getD 7 defaultCertificate
def half0013Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0014 : Certificate := decoded.getD 8 defaultCertificate
def half0014Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0015 : Certificate := decoded.getD 9 defaultCertificate
def half0015Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0016 : Certificate := decoded.getD 10 defaultCertificate
def half0016Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0017 : Certificate := decoded.getD 11 defaultCertificate
def half0017Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0018 : Certificate := decoded.getD 12 defaultCertificate
def half0018Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0019 : Certificate := decoded.getD 13 defaultCertificate
def half0019Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0020 : Certificate := decoded.getD 14 defaultCertificate
def half0020Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0021 : Certificate := decoded.getD 15 defaultCertificate
def half0021Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block000.half0003, GramData.Block000.half0003Geometry, half0003, half0003Plan⟩,
  ⟨GramData.Block000.half0004, GramData.Block000.half0004Geometry, half0004, half0004Plan⟩,
  ⟨GramData.Block000.half0005, GramData.Block000.half0005Geometry, half0005, half0005Plan⟩,
  ⟨GramData.Block000.half0009, GramData.Block000.half0009Geometry, half0009, half0009Plan⟩,
  ⟨GramData.Block000.half0010, GramData.Block000.half0010Geometry, half0010, half0010Plan⟩,
  ⟨GramData.Block000.half0011, GramData.Block000.half0011Geometry, half0011, half0011Plan⟩,
  ⟨GramData.Block000.half0012, GramData.Block000.half0012Geometry, half0012, half0012Plan⟩,
  ⟨GramData.Block000.half0013, GramData.Block000.half0013Geometry, half0013, half0013Plan⟩,
  ⟨GramData.Block000.half0014, GramData.Block000.half0014Geometry, half0014, half0014Plan⟩,
  ⟨GramData.Block000.half0015, GramData.Block000.half0015Geometry, half0015, half0015Plan⟩,
  ⟨GramData.Block000.half0016, GramData.Block000.half0016Geometry, half0016, half0016Plan⟩,
  ⟨GramData.Block000.half0017, GramData.Block000.half0017Geometry, half0017, half0017Plan⟩,
  ⟨GramData.Block000.half0018, GramData.Block000.half0018Geometry, half0018, half0018Plan⟩,
  ⟨GramData.Block000.half0019, GramData.Block000.half0019Geometry, half0019, half0019Plan⟩,
  ⟨GramData.Block000.half0020, GramData.Block000.half0020Geometry, half0020, half0020Plan⟩,
  ⟨GramData.Block000.half0021, GramData.Block000.half0021Geometry, half0021, half0021Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0003_checked : Entry.check
    ⟨GramData.Block000.half0003, GramData.Block000.half0003Geometry, half0003, half0003Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0003_check : check GramData.Block000.half0003 GramData.Block000.half0003Geometry half0003 = true :=
  (Bool.and_eq_true_iff.mp half0003_checked).1
theorem half0003_plan_check : HalfRowSemantics.check GramData.Block000.half0003.rows
    GramData.Block000.half0003Geometry HalfCapacityData.lines half0003Plan = true :=
  (Bool.and_eq_true_iff.mp half0003_checked).2

private theorem half0004_checked : Entry.check
    ⟨GramData.Block000.half0004, GramData.Block000.half0004Geometry, half0004, half0004Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0004_check : check GramData.Block000.half0004 GramData.Block000.half0004Geometry half0004 = true :=
  (Bool.and_eq_true_iff.mp half0004_checked).1
theorem half0004_plan_check : HalfRowSemantics.check GramData.Block000.half0004.rows
    GramData.Block000.half0004Geometry HalfCapacityData.lines half0004Plan = true :=
  (Bool.and_eq_true_iff.mp half0004_checked).2

private theorem half0005_checked : Entry.check
    ⟨GramData.Block000.half0005, GramData.Block000.half0005Geometry, half0005, half0005Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0005_check : check GramData.Block000.half0005 GramData.Block000.half0005Geometry half0005 = true :=
  (Bool.and_eq_true_iff.mp half0005_checked).1
theorem half0005_plan_check : HalfRowSemantics.check GramData.Block000.half0005.rows
    GramData.Block000.half0005Geometry HalfCapacityData.lines half0005Plan = true :=
  (Bool.and_eq_true_iff.mp half0005_checked).2

private theorem half0009_checked : Entry.check
    ⟨GramData.Block000.half0009, GramData.Block000.half0009Geometry, half0009, half0009Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0009_check : check GramData.Block000.half0009 GramData.Block000.half0009Geometry half0009 = true :=
  (Bool.and_eq_true_iff.mp half0009_checked).1
theorem half0009_plan_check : HalfRowSemantics.check GramData.Block000.half0009.rows
    GramData.Block000.half0009Geometry HalfCapacityData.lines half0009Plan = true :=
  (Bool.and_eq_true_iff.mp half0009_checked).2

private theorem half0010_checked : Entry.check
    ⟨GramData.Block000.half0010, GramData.Block000.half0010Geometry, half0010, half0010Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0010_check : check GramData.Block000.half0010 GramData.Block000.half0010Geometry half0010 = true :=
  (Bool.and_eq_true_iff.mp half0010_checked).1
theorem half0010_plan_check : HalfRowSemantics.check GramData.Block000.half0010.rows
    GramData.Block000.half0010Geometry HalfCapacityData.lines half0010Plan = true :=
  (Bool.and_eq_true_iff.mp half0010_checked).2

private theorem half0011_checked : Entry.check
    ⟨GramData.Block000.half0011, GramData.Block000.half0011Geometry, half0011, half0011Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0011_check : check GramData.Block000.half0011 GramData.Block000.half0011Geometry half0011 = true :=
  (Bool.and_eq_true_iff.mp half0011_checked).1
theorem half0011_plan_check : HalfRowSemantics.check GramData.Block000.half0011.rows
    GramData.Block000.half0011Geometry HalfCapacityData.lines half0011Plan = true :=
  (Bool.and_eq_true_iff.mp half0011_checked).2

private theorem half0012_checked : Entry.check
    ⟨GramData.Block000.half0012, GramData.Block000.half0012Geometry, half0012, half0012Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0012_check : check GramData.Block000.half0012 GramData.Block000.half0012Geometry half0012 = true :=
  (Bool.and_eq_true_iff.mp half0012_checked).1
theorem half0012_plan_check : HalfRowSemantics.check GramData.Block000.half0012.rows
    GramData.Block000.half0012Geometry HalfCapacityData.lines half0012Plan = true :=
  (Bool.and_eq_true_iff.mp half0012_checked).2

private theorem half0013_checked : Entry.check
    ⟨GramData.Block000.half0013, GramData.Block000.half0013Geometry, half0013, half0013Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0013_check : check GramData.Block000.half0013 GramData.Block000.half0013Geometry half0013 = true :=
  (Bool.and_eq_true_iff.mp half0013_checked).1
theorem half0013_plan_check : HalfRowSemantics.check GramData.Block000.half0013.rows
    GramData.Block000.half0013Geometry HalfCapacityData.lines half0013Plan = true :=
  (Bool.and_eq_true_iff.mp half0013_checked).2

private theorem half0014_checked : Entry.check
    ⟨GramData.Block000.half0014, GramData.Block000.half0014Geometry, half0014, half0014Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0014_check : check GramData.Block000.half0014 GramData.Block000.half0014Geometry half0014 = true :=
  (Bool.and_eq_true_iff.mp half0014_checked).1
theorem half0014_plan_check : HalfRowSemantics.check GramData.Block000.half0014.rows
    GramData.Block000.half0014Geometry HalfCapacityData.lines half0014Plan = true :=
  (Bool.and_eq_true_iff.mp half0014_checked).2

private theorem half0015_checked : Entry.check
    ⟨GramData.Block000.half0015, GramData.Block000.half0015Geometry, half0015, half0015Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0015_check : check GramData.Block000.half0015 GramData.Block000.half0015Geometry half0015 = true :=
  (Bool.and_eq_true_iff.mp half0015_checked).1
theorem half0015_plan_check : HalfRowSemantics.check GramData.Block000.half0015.rows
    GramData.Block000.half0015Geometry HalfCapacityData.lines half0015Plan = true :=
  (Bool.and_eq_true_iff.mp half0015_checked).2

private theorem half0016_checked : Entry.check
    ⟨GramData.Block000.half0016, GramData.Block000.half0016Geometry, half0016, half0016Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0016_check : check GramData.Block000.half0016 GramData.Block000.half0016Geometry half0016 = true :=
  (Bool.and_eq_true_iff.mp half0016_checked).1
theorem half0016_plan_check : HalfRowSemantics.check GramData.Block000.half0016.rows
    GramData.Block000.half0016Geometry HalfCapacityData.lines half0016Plan = true :=
  (Bool.and_eq_true_iff.mp half0016_checked).2

private theorem half0017_checked : Entry.check
    ⟨GramData.Block000.half0017, GramData.Block000.half0017Geometry, half0017, half0017Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0017_check : check GramData.Block000.half0017 GramData.Block000.half0017Geometry half0017 = true :=
  (Bool.and_eq_true_iff.mp half0017_checked).1
theorem half0017_plan_check : HalfRowSemantics.check GramData.Block000.half0017.rows
    GramData.Block000.half0017Geometry HalfCapacityData.lines half0017Plan = true :=
  (Bool.and_eq_true_iff.mp half0017_checked).2

private theorem half0018_checked : Entry.check
    ⟨GramData.Block000.half0018, GramData.Block000.half0018Geometry, half0018, half0018Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0018_check : check GramData.Block000.half0018 GramData.Block000.half0018Geometry half0018 = true :=
  (Bool.and_eq_true_iff.mp half0018_checked).1
theorem half0018_plan_check : HalfRowSemantics.check GramData.Block000.half0018.rows
    GramData.Block000.half0018Geometry HalfCapacityData.lines half0018Plan = true :=
  (Bool.and_eq_true_iff.mp half0018_checked).2

private theorem half0019_checked : Entry.check
    ⟨GramData.Block000.half0019, GramData.Block000.half0019Geometry, half0019, half0019Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0019_check : check GramData.Block000.half0019 GramData.Block000.half0019Geometry half0019 = true :=
  (Bool.and_eq_true_iff.mp half0019_checked).1
theorem half0019_plan_check : HalfRowSemantics.check GramData.Block000.half0019.rows
    GramData.Block000.half0019Geometry HalfCapacityData.lines half0019Plan = true :=
  (Bool.and_eq_true_iff.mp half0019_checked).2

private theorem half0020_checked : Entry.check
    ⟨GramData.Block000.half0020, GramData.Block000.half0020Geometry, half0020, half0020Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0020_check : check GramData.Block000.half0020 GramData.Block000.half0020Geometry half0020 = true :=
  (Bool.and_eq_true_iff.mp half0020_checked).1
theorem half0020_plan_check : HalfRowSemantics.check GramData.Block000.half0020.rows
    GramData.Block000.half0020Geometry HalfCapacityData.lines half0020Plan = true :=
  (Bool.and_eq_true_iff.mp half0020_checked).2

private theorem half0021_checked : Entry.check
    ⟨GramData.Block000.half0021, GramData.Block000.half0021Geometry, half0021, half0021Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0021_check : check GramData.Block000.half0021 GramData.Block000.half0021Geometry half0021 = true :=
  (Bool.and_eq_true_iff.mp half0021_checked).1
theorem half0021_plan_check : HalfRowSemantics.check GramData.Block000.half0021.rows
    GramData.Block000.half0021Geometry HalfCapacityData.lines half0021Plan = true :=
  (Bool.and_eq_true_iff.mp half0021_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block000
