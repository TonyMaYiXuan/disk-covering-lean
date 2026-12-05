module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block022
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block022
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block022
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gipocz 1 -s1nkj 1 -ggqcj1 1 -1k12fu 1 @8,1 1zbtz @4,1 rzevc jk2fm 2ga5n0 -4d3pqy 1 fy9t9m 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 1k12ft 1 -gjdgxt \
2 -1 2 @4,1 2n4et -1 1k12fv 230h4a 1n1m9m -22mbqq 1 geoglp @m,5 @i,4 @18,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r @2g,2 s1nki @1u,6 nskv -1 s1nkk @m,1 \
1me049 -2ud1cd 1 gaib7y @18,9 @36,4 @m,2 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4a,2 s1nki rzevc 23cztu 1mpcgc @3o,8 @4w,c @m,2 @5i,k @m,a @5i,c 2yt1uz 1f3yq9 \
@5i,k @m,2 @5i,k @m,a -gdfn56 1 2bw033 @1y,5 @4,1 3apdw @4,1 ruxnb n14b6 2e386l -1apnfc 1 ghjec5 @2g,7 @14,2 @q,2 -2bw034 @m,3 @4,1 @m,3 -53zb1f 1 fq8fwk \
@m,5"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0376 : Certificate := decoded.getD 0 defaultCertificate
def half0376Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0377 : Certificate := decoded.getD 1 defaultCertificate
def half0377Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0378 : Certificate := decoded.getD 2 defaultCertificate
def half0378Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0379 : Certificate := decoded.getD 3 defaultCertificate
def half0379Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0380 : Certificate := decoded.getD 4 defaultCertificate
def half0380Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0381 : Certificate := decoded.getD 5 defaultCertificate
def half0381Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0382 : Certificate := decoded.getD 6 defaultCertificate
def half0382Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0383 : Certificate := decoded.getD 7 defaultCertificate
def half0383Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0384 : Certificate := decoded.getD 8 defaultCertificate
def half0384Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0385 : Certificate := decoded.getD 9 defaultCertificate
def half0385Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0386 : Certificate := decoded.getD 10 defaultCertificate
def half0386Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0387 : Certificate := decoded.getD 11 defaultCertificate
def half0387Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0388 : Certificate := decoded.getD 12 defaultCertificate
def half0388Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0389 : Certificate := decoded.getD 13 defaultCertificate
def half0389Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0390 : Certificate := decoded.getD 14 defaultCertificate
def half0390Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0391 : Certificate := decoded.getD 15 defaultCertificate
def half0391Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block022.half0376, GramData.Block022.half0376Geometry, half0376, half0376Plan⟩,
  ⟨GramData.Block022.half0377, GramData.Block022.half0377Geometry, half0377, half0377Plan⟩,
  ⟨GramData.Block022.half0378, GramData.Block022.half0378Geometry, half0378, half0378Plan⟩,
  ⟨GramData.Block022.half0379, GramData.Block022.half0379Geometry, half0379, half0379Plan⟩,
  ⟨GramData.Block022.half0380, GramData.Block022.half0380Geometry, half0380, half0380Plan⟩,
  ⟨GramData.Block022.half0381, GramData.Block022.half0381Geometry, half0381, half0381Plan⟩,
  ⟨GramData.Block022.half0382, GramData.Block022.half0382Geometry, half0382, half0382Plan⟩,
  ⟨GramData.Block022.half0383, GramData.Block022.half0383Geometry, half0383, half0383Plan⟩,
  ⟨GramData.Block022.half0384, GramData.Block022.half0384Geometry, half0384, half0384Plan⟩,
  ⟨GramData.Block022.half0385, GramData.Block022.half0385Geometry, half0385, half0385Plan⟩,
  ⟨GramData.Block022.half0386, GramData.Block022.half0386Geometry, half0386, half0386Plan⟩,
  ⟨GramData.Block022.half0387, GramData.Block022.half0387Geometry, half0387, half0387Plan⟩,
  ⟨GramData.Block022.half0388, GramData.Block022.half0388Geometry, half0388, half0388Plan⟩,
  ⟨GramData.Block022.half0389, GramData.Block022.half0389Geometry, half0389, half0389Plan⟩,
  ⟨GramData.Block022.half0390, GramData.Block022.half0390Geometry, half0390, half0390Plan⟩,
  ⟨GramData.Block022.half0391, GramData.Block022.half0391Geometry, half0391, half0391Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0376_checked : Entry.check
    ⟨GramData.Block022.half0376, GramData.Block022.half0376Geometry, half0376, half0376Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0376_check : check GramData.Block022.half0376 GramData.Block022.half0376Geometry half0376 = true :=
  (Bool.and_eq_true_iff.mp half0376_checked).1
theorem half0376_plan_check : HalfRowSemantics.check GramData.Block022.half0376.rows
    GramData.Block022.half0376Geometry HalfCapacityData.lines half0376Plan = true :=
  (Bool.and_eq_true_iff.mp half0376_checked).2

private theorem half0377_checked : Entry.check
    ⟨GramData.Block022.half0377, GramData.Block022.half0377Geometry, half0377, half0377Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0377_check : check GramData.Block022.half0377 GramData.Block022.half0377Geometry half0377 = true :=
  (Bool.and_eq_true_iff.mp half0377_checked).1
theorem half0377_plan_check : HalfRowSemantics.check GramData.Block022.half0377.rows
    GramData.Block022.half0377Geometry HalfCapacityData.lines half0377Plan = true :=
  (Bool.and_eq_true_iff.mp half0377_checked).2

private theorem half0378_checked : Entry.check
    ⟨GramData.Block022.half0378, GramData.Block022.half0378Geometry, half0378, half0378Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0378_check : check GramData.Block022.half0378 GramData.Block022.half0378Geometry half0378 = true :=
  (Bool.and_eq_true_iff.mp half0378_checked).1
theorem half0378_plan_check : HalfRowSemantics.check GramData.Block022.half0378.rows
    GramData.Block022.half0378Geometry HalfCapacityData.lines half0378Plan = true :=
  (Bool.and_eq_true_iff.mp half0378_checked).2

private theorem half0379_checked : Entry.check
    ⟨GramData.Block022.half0379, GramData.Block022.half0379Geometry, half0379, half0379Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0379_check : check GramData.Block022.half0379 GramData.Block022.half0379Geometry half0379 = true :=
  (Bool.and_eq_true_iff.mp half0379_checked).1
theorem half0379_plan_check : HalfRowSemantics.check GramData.Block022.half0379.rows
    GramData.Block022.half0379Geometry HalfCapacityData.lines half0379Plan = true :=
  (Bool.and_eq_true_iff.mp half0379_checked).2

private theorem half0380_checked : Entry.check
    ⟨GramData.Block022.half0380, GramData.Block022.half0380Geometry, half0380, half0380Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0380_check : check GramData.Block022.half0380 GramData.Block022.half0380Geometry half0380 = true :=
  (Bool.and_eq_true_iff.mp half0380_checked).1
theorem half0380_plan_check : HalfRowSemantics.check GramData.Block022.half0380.rows
    GramData.Block022.half0380Geometry HalfCapacityData.lines half0380Plan = true :=
  (Bool.and_eq_true_iff.mp half0380_checked).2

private theorem half0381_checked : Entry.check
    ⟨GramData.Block022.half0381, GramData.Block022.half0381Geometry, half0381, half0381Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0381_check : check GramData.Block022.half0381 GramData.Block022.half0381Geometry half0381 = true :=
  (Bool.and_eq_true_iff.mp half0381_checked).1
theorem half0381_plan_check : HalfRowSemantics.check GramData.Block022.half0381.rows
    GramData.Block022.half0381Geometry HalfCapacityData.lines half0381Plan = true :=
  (Bool.and_eq_true_iff.mp half0381_checked).2

private theorem half0382_checked : Entry.check
    ⟨GramData.Block022.half0382, GramData.Block022.half0382Geometry, half0382, half0382Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0382_check : check GramData.Block022.half0382 GramData.Block022.half0382Geometry half0382 = true :=
  (Bool.and_eq_true_iff.mp half0382_checked).1
theorem half0382_plan_check : HalfRowSemantics.check GramData.Block022.half0382.rows
    GramData.Block022.half0382Geometry HalfCapacityData.lines half0382Plan = true :=
  (Bool.and_eq_true_iff.mp half0382_checked).2

private theorem half0383_checked : Entry.check
    ⟨GramData.Block022.half0383, GramData.Block022.half0383Geometry, half0383, half0383Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0383_check : check GramData.Block022.half0383 GramData.Block022.half0383Geometry half0383 = true :=
  (Bool.and_eq_true_iff.mp half0383_checked).1
theorem half0383_plan_check : HalfRowSemantics.check GramData.Block022.half0383.rows
    GramData.Block022.half0383Geometry HalfCapacityData.lines half0383Plan = true :=
  (Bool.and_eq_true_iff.mp half0383_checked).2

private theorem half0384_checked : Entry.check
    ⟨GramData.Block022.half0384, GramData.Block022.half0384Geometry, half0384, half0384Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0384_check : check GramData.Block022.half0384 GramData.Block022.half0384Geometry half0384 = true :=
  (Bool.and_eq_true_iff.mp half0384_checked).1
theorem half0384_plan_check : HalfRowSemantics.check GramData.Block022.half0384.rows
    GramData.Block022.half0384Geometry HalfCapacityData.lines half0384Plan = true :=
  (Bool.and_eq_true_iff.mp half0384_checked).2

private theorem half0385_checked : Entry.check
    ⟨GramData.Block022.half0385, GramData.Block022.half0385Geometry, half0385, half0385Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0385_check : check GramData.Block022.half0385 GramData.Block022.half0385Geometry half0385 = true :=
  (Bool.and_eq_true_iff.mp half0385_checked).1
theorem half0385_plan_check : HalfRowSemantics.check GramData.Block022.half0385.rows
    GramData.Block022.half0385Geometry HalfCapacityData.lines half0385Plan = true :=
  (Bool.and_eq_true_iff.mp half0385_checked).2

private theorem half0386_checked : Entry.check
    ⟨GramData.Block022.half0386, GramData.Block022.half0386Geometry, half0386, half0386Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0386_check : check GramData.Block022.half0386 GramData.Block022.half0386Geometry half0386 = true :=
  (Bool.and_eq_true_iff.mp half0386_checked).1
theorem half0386_plan_check : HalfRowSemantics.check GramData.Block022.half0386.rows
    GramData.Block022.half0386Geometry HalfCapacityData.lines half0386Plan = true :=
  (Bool.and_eq_true_iff.mp half0386_checked).2

private theorem half0387_checked : Entry.check
    ⟨GramData.Block022.half0387, GramData.Block022.half0387Geometry, half0387, half0387Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0387_check : check GramData.Block022.half0387 GramData.Block022.half0387Geometry half0387 = true :=
  (Bool.and_eq_true_iff.mp half0387_checked).1
theorem half0387_plan_check : HalfRowSemantics.check GramData.Block022.half0387.rows
    GramData.Block022.half0387Geometry HalfCapacityData.lines half0387Plan = true :=
  (Bool.and_eq_true_iff.mp half0387_checked).2

private theorem half0388_checked : Entry.check
    ⟨GramData.Block022.half0388, GramData.Block022.half0388Geometry, half0388, half0388Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0388_check : check GramData.Block022.half0388 GramData.Block022.half0388Geometry half0388 = true :=
  (Bool.and_eq_true_iff.mp half0388_checked).1
theorem half0388_plan_check : HalfRowSemantics.check GramData.Block022.half0388.rows
    GramData.Block022.half0388Geometry HalfCapacityData.lines half0388Plan = true :=
  (Bool.and_eq_true_iff.mp half0388_checked).2

private theorem half0389_checked : Entry.check
    ⟨GramData.Block022.half0389, GramData.Block022.half0389Geometry, half0389, half0389Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0389_check : check GramData.Block022.half0389 GramData.Block022.half0389Geometry half0389 = true :=
  (Bool.and_eq_true_iff.mp half0389_checked).1
theorem half0389_plan_check : HalfRowSemantics.check GramData.Block022.half0389.rows
    GramData.Block022.half0389Geometry HalfCapacityData.lines half0389Plan = true :=
  (Bool.and_eq_true_iff.mp half0389_checked).2

private theorem half0390_checked : Entry.check
    ⟨GramData.Block022.half0390, GramData.Block022.half0390Geometry, half0390, half0390Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0390_check : check GramData.Block022.half0390 GramData.Block022.half0390Geometry half0390 = true :=
  (Bool.and_eq_true_iff.mp half0390_checked).1
theorem half0390_plan_check : HalfRowSemantics.check GramData.Block022.half0390.rows
    GramData.Block022.half0390Geometry HalfCapacityData.lines half0390Plan = true :=
  (Bool.and_eq_true_iff.mp half0390_checked).2

private theorem half0391_checked : Entry.check
    ⟨GramData.Block022.half0391, GramData.Block022.half0391Geometry, half0391, half0391Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0391_check : check GramData.Block022.half0391 GramData.Block022.half0391Geometry half0391 = true :=
  (Bool.and_eq_true_iff.mp half0391_checked).1
theorem half0391_plan_check : HalfRowSemantics.check GramData.Block022.half0391.rows
    GramData.Block022.half0391Geometry HalfCapacityData.lines half0391Plan = true :=
  (Bool.and_eq_true_iff.mp half0391_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block022
