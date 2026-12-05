module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block011
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block011
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block011
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 -1k12fu 1 -gdfn56 1 -2bw034 1 @8,1 3apdw @4,1 ruxnb 0 262pqt -53zb1f 1 fq8fwk 1 -eypl0t 1 71hxej 1 -g8ttoz 1 33k8ci @m,3 2bw033 @4,2 \
4ltg8 @4,1 ro89g 0 28e195 -ip8p4 1 gj2w74 @m,5 @14,4 @q,2 -33k8cj @m,3 @4,1 @m,3 -5ug6xo 1 fgxt8e @m,r @1u,4 @2k,2 1k12ft @4,2 7wiu3 @4,1 1jj5wq 0 28bezq \
@1u,8 @32,4 @18,4 @m,2 @4,1 @m,3 @32,8 @m,m @3k,4 @1u,5 3apdw @4,1 ruxnb mzlxb 2e3tsc -1apnfc 1 ghjec5 @18,9 @4w,8 @m,2 @1u,c @m,i @5i,c rt4wf 2b1kbp \
@5i,k @m,2 @5i,k @m,a -fvqfcm 1 4m3qwy @1y,5 @4,1 d3ece @4,1 1ijikh 0 1a52zq 11dth3 1 gi76co @2g,7 @14,2 @q,2 -4m3qwz @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0194 : Certificate := decoded.getD 0 defaultCertificate
def half0194Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0195 : Certificate := decoded.getD 1 defaultCertificate
def half0195Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0196 : Certificate := decoded.getD 2 defaultCertificate
def half0196Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0197 : Certificate := decoded.getD 3 defaultCertificate
def half0197Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0198 : Certificate := decoded.getD 4 defaultCertificate
def half0198Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0199 : Certificate := decoded.getD 5 defaultCertificate
def half0199Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0200 : Certificate := decoded.getD 6 defaultCertificate
def half0200Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0201 : Certificate := decoded.getD 7 defaultCertificate
def half0201Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0202 : Certificate := decoded.getD 8 defaultCertificate
def half0202Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0203 : Certificate := decoded.getD 9 defaultCertificate
def half0203Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0204 : Certificate := decoded.getD 10 defaultCertificate
def half0204Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0205 : Certificate := decoded.getD 11 defaultCertificate
def half0205Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0206 : Certificate := decoded.getD 12 defaultCertificate
def half0206Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0210 : Certificate := decoded.getD 13 defaultCertificate
def half0210Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0211 : Certificate := decoded.getD 14 defaultCertificate
def half0211Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0212 : Certificate := decoded.getD 15 defaultCertificate
def half0212Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block011.half0194, GramData.Block011.half0194Geometry, half0194, half0194Plan⟩,
  ⟨GramData.Block011.half0195, GramData.Block011.half0195Geometry, half0195, half0195Plan⟩,
  ⟨GramData.Block011.half0196, GramData.Block011.half0196Geometry, half0196, half0196Plan⟩,
  ⟨GramData.Block011.half0197, GramData.Block011.half0197Geometry, half0197, half0197Plan⟩,
  ⟨GramData.Block011.half0198, GramData.Block011.half0198Geometry, half0198, half0198Plan⟩,
  ⟨GramData.Block011.half0199, GramData.Block011.half0199Geometry, half0199, half0199Plan⟩,
  ⟨GramData.Block011.half0200, GramData.Block011.half0200Geometry, half0200, half0200Plan⟩,
  ⟨GramData.Block011.half0201, GramData.Block011.half0201Geometry, half0201, half0201Plan⟩,
  ⟨GramData.Block011.half0202, GramData.Block011.half0202Geometry, half0202, half0202Plan⟩,
  ⟨GramData.Block011.half0203, GramData.Block011.half0203Geometry, half0203, half0203Plan⟩,
  ⟨GramData.Block011.half0204, GramData.Block011.half0204Geometry, half0204, half0204Plan⟩,
  ⟨GramData.Block011.half0205, GramData.Block011.half0205Geometry, half0205, half0205Plan⟩,
  ⟨GramData.Block011.half0206, GramData.Block011.half0206Geometry, half0206, half0206Plan⟩,
  ⟨GramData.Block011.half0210, GramData.Block011.half0210Geometry, half0210, half0210Plan⟩,
  ⟨GramData.Block011.half0211, GramData.Block011.half0211Geometry, half0211, half0211Plan⟩,
  ⟨GramData.Block011.half0212, GramData.Block011.half0212Geometry, half0212, half0212Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0194_checked : Entry.check
    ⟨GramData.Block011.half0194, GramData.Block011.half0194Geometry, half0194, half0194Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0194_check : check GramData.Block011.half0194 GramData.Block011.half0194Geometry half0194 = true :=
  (Bool.and_eq_true_iff.mp half0194_checked).1
theorem half0194_plan_check : HalfRowSemantics.check GramData.Block011.half0194.rows
    GramData.Block011.half0194Geometry HalfCapacityData.lines half0194Plan = true :=
  (Bool.and_eq_true_iff.mp half0194_checked).2

private theorem half0195_checked : Entry.check
    ⟨GramData.Block011.half0195, GramData.Block011.half0195Geometry, half0195, half0195Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0195_check : check GramData.Block011.half0195 GramData.Block011.half0195Geometry half0195 = true :=
  (Bool.and_eq_true_iff.mp half0195_checked).1
theorem half0195_plan_check : HalfRowSemantics.check GramData.Block011.half0195.rows
    GramData.Block011.half0195Geometry HalfCapacityData.lines half0195Plan = true :=
  (Bool.and_eq_true_iff.mp half0195_checked).2

private theorem half0196_checked : Entry.check
    ⟨GramData.Block011.half0196, GramData.Block011.half0196Geometry, half0196, half0196Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0196_check : check GramData.Block011.half0196 GramData.Block011.half0196Geometry half0196 = true :=
  (Bool.and_eq_true_iff.mp half0196_checked).1
theorem half0196_plan_check : HalfRowSemantics.check GramData.Block011.half0196.rows
    GramData.Block011.half0196Geometry HalfCapacityData.lines half0196Plan = true :=
  (Bool.and_eq_true_iff.mp half0196_checked).2

private theorem half0197_checked : Entry.check
    ⟨GramData.Block011.half0197, GramData.Block011.half0197Geometry, half0197, half0197Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0197_check : check GramData.Block011.half0197 GramData.Block011.half0197Geometry half0197 = true :=
  (Bool.and_eq_true_iff.mp half0197_checked).1
theorem half0197_plan_check : HalfRowSemantics.check GramData.Block011.half0197.rows
    GramData.Block011.half0197Geometry HalfCapacityData.lines half0197Plan = true :=
  (Bool.and_eq_true_iff.mp half0197_checked).2

private theorem half0198_checked : Entry.check
    ⟨GramData.Block011.half0198, GramData.Block011.half0198Geometry, half0198, half0198Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0198_check : check GramData.Block011.half0198 GramData.Block011.half0198Geometry half0198 = true :=
  (Bool.and_eq_true_iff.mp half0198_checked).1
theorem half0198_plan_check : HalfRowSemantics.check GramData.Block011.half0198.rows
    GramData.Block011.half0198Geometry HalfCapacityData.lines half0198Plan = true :=
  (Bool.and_eq_true_iff.mp half0198_checked).2

private theorem half0199_checked : Entry.check
    ⟨GramData.Block011.half0199, GramData.Block011.half0199Geometry, half0199, half0199Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0199_check : check GramData.Block011.half0199 GramData.Block011.half0199Geometry half0199 = true :=
  (Bool.and_eq_true_iff.mp half0199_checked).1
theorem half0199_plan_check : HalfRowSemantics.check GramData.Block011.half0199.rows
    GramData.Block011.half0199Geometry HalfCapacityData.lines half0199Plan = true :=
  (Bool.and_eq_true_iff.mp half0199_checked).2

private theorem half0200_checked : Entry.check
    ⟨GramData.Block011.half0200, GramData.Block011.half0200Geometry, half0200, half0200Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0200_check : check GramData.Block011.half0200 GramData.Block011.half0200Geometry half0200 = true :=
  (Bool.and_eq_true_iff.mp half0200_checked).1
theorem half0200_plan_check : HalfRowSemantics.check GramData.Block011.half0200.rows
    GramData.Block011.half0200Geometry HalfCapacityData.lines half0200Plan = true :=
  (Bool.and_eq_true_iff.mp half0200_checked).2

private theorem half0201_checked : Entry.check
    ⟨GramData.Block011.half0201, GramData.Block011.half0201Geometry, half0201, half0201Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0201_check : check GramData.Block011.half0201 GramData.Block011.half0201Geometry half0201 = true :=
  (Bool.and_eq_true_iff.mp half0201_checked).1
theorem half0201_plan_check : HalfRowSemantics.check GramData.Block011.half0201.rows
    GramData.Block011.half0201Geometry HalfCapacityData.lines half0201Plan = true :=
  (Bool.and_eq_true_iff.mp half0201_checked).2

private theorem half0202_checked : Entry.check
    ⟨GramData.Block011.half0202, GramData.Block011.half0202Geometry, half0202, half0202Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0202_check : check GramData.Block011.half0202 GramData.Block011.half0202Geometry half0202 = true :=
  (Bool.and_eq_true_iff.mp half0202_checked).1
theorem half0202_plan_check : HalfRowSemantics.check GramData.Block011.half0202.rows
    GramData.Block011.half0202Geometry HalfCapacityData.lines half0202Plan = true :=
  (Bool.and_eq_true_iff.mp half0202_checked).2

private theorem half0203_checked : Entry.check
    ⟨GramData.Block011.half0203, GramData.Block011.half0203Geometry, half0203, half0203Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0203_check : check GramData.Block011.half0203 GramData.Block011.half0203Geometry half0203 = true :=
  (Bool.and_eq_true_iff.mp half0203_checked).1
theorem half0203_plan_check : HalfRowSemantics.check GramData.Block011.half0203.rows
    GramData.Block011.half0203Geometry HalfCapacityData.lines half0203Plan = true :=
  (Bool.and_eq_true_iff.mp half0203_checked).2

private theorem half0204_checked : Entry.check
    ⟨GramData.Block011.half0204, GramData.Block011.half0204Geometry, half0204, half0204Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0204_check : check GramData.Block011.half0204 GramData.Block011.half0204Geometry half0204 = true :=
  (Bool.and_eq_true_iff.mp half0204_checked).1
theorem half0204_plan_check : HalfRowSemantics.check GramData.Block011.half0204.rows
    GramData.Block011.half0204Geometry HalfCapacityData.lines half0204Plan = true :=
  (Bool.and_eq_true_iff.mp half0204_checked).2

private theorem half0205_checked : Entry.check
    ⟨GramData.Block011.half0205, GramData.Block011.half0205Geometry, half0205, half0205Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0205_check : check GramData.Block011.half0205 GramData.Block011.half0205Geometry half0205 = true :=
  (Bool.and_eq_true_iff.mp half0205_checked).1
theorem half0205_plan_check : HalfRowSemantics.check GramData.Block011.half0205.rows
    GramData.Block011.half0205Geometry HalfCapacityData.lines half0205Plan = true :=
  (Bool.and_eq_true_iff.mp half0205_checked).2

private theorem half0206_checked : Entry.check
    ⟨GramData.Block011.half0206, GramData.Block011.half0206Geometry, half0206, half0206Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0206_check : check GramData.Block011.half0206 GramData.Block011.half0206Geometry half0206 = true :=
  (Bool.and_eq_true_iff.mp half0206_checked).1
theorem half0206_plan_check : HalfRowSemantics.check GramData.Block011.half0206.rows
    GramData.Block011.half0206Geometry HalfCapacityData.lines half0206Plan = true :=
  (Bool.and_eq_true_iff.mp half0206_checked).2

private theorem half0210_checked : Entry.check
    ⟨GramData.Block011.half0210, GramData.Block011.half0210Geometry, half0210, half0210Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0210_check : check GramData.Block011.half0210 GramData.Block011.half0210Geometry half0210 = true :=
  (Bool.and_eq_true_iff.mp half0210_checked).1
theorem half0210_plan_check : HalfRowSemantics.check GramData.Block011.half0210.rows
    GramData.Block011.half0210Geometry HalfCapacityData.lines half0210Plan = true :=
  (Bool.and_eq_true_iff.mp half0210_checked).2

private theorem half0211_checked : Entry.check
    ⟨GramData.Block011.half0211, GramData.Block011.half0211Geometry, half0211, half0211Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0211_check : check GramData.Block011.half0211 GramData.Block011.half0211Geometry half0211 = true :=
  (Bool.and_eq_true_iff.mp half0211_checked).1
theorem half0211_plan_check : HalfRowSemantics.check GramData.Block011.half0211.rows
    GramData.Block011.half0211Geometry HalfCapacityData.lines half0211Plan = true :=
  (Bool.and_eq_true_iff.mp half0211_checked).2

private theorem half0212_checked : Entry.check
    ⟨GramData.Block011.half0212, GramData.Block011.half0212Geometry, half0212, half0212Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0212_check : check GramData.Block011.half0212 GramData.Block011.half0212Geometry half0212 = true :=
  (Bool.and_eq_true_iff.mp half0212_checked).1
theorem half0212_plan_check : HalfRowSemantics.check GramData.Block011.half0212.rows
    GramData.Block011.half0212Geometry HalfCapacityData.lines half0212Plan = true :=
  (Bool.and_eq_true_iff.mp half0212_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block011
