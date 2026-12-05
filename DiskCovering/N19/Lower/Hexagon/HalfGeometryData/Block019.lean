module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block019
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block019
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block019
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -dyovli 1 -8v0mln 1 -c20bsk 1 -bbk7xe 1 @8,1 1wojsz @4,1 2gjlbs 0 5o6cpo -bozr32 1 bozr31 1 -eypl0t 1 71hxej @e,2 @m,l @i,2 bbk7xd @q,3 8v0mlm \
@m,3 @4,1 @m,1 2crhdp 4ete8j 8f2ivb 1 e8gosr @e,6 @18,b @m,2 @1u,k @m,a -ggqcj1 1 1k12ft 1 -gjdgxt 2 -1 2 @4,1 2n4et -1 1k12fv 0 n1mf3 -22mbqq 1 geoglp \
@m,5 @i,4 @q,2 -1k12fu @8,2 2n4et @4,1 @m,3 -3lvkei 1 g51a6x @m,r @1u,d 24e9mc @1u,l @m,1 @1u,l @m,9 -gipocz 1 s1nki @1u,6 nskv -1 s1nkk 0 23cztw -2ud1cd \
1 gaib7y @18,9 @q,2 -s1nkj @8,2 nskv @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 1zbtz s1nki rzevc @3o,a @14,4 @32,4 @m,2 @4,1 @m,3 -4d3pqy 1 fy9t9m @m,5"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0328 : Certificate := decoded.getD 0 defaultCertificate
def half0328Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0329 : Certificate := decoded.getD 1 defaultCertificate
def half0329Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0330 : Certificate := decoded.getD 2 defaultCertificate
def half0330Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0331 : Certificate := decoded.getD 3 defaultCertificate
def half0331Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0332 : Certificate := decoded.getD 4 defaultCertificate
def half0332Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0333 : Certificate := decoded.getD 5 defaultCertificate
def half0333Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0334 : Certificate := decoded.getD 6 defaultCertificate
def half0334Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0335 : Certificate := decoded.getD 7 defaultCertificate
def half0335Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0336 : Certificate := decoded.getD 8 defaultCertificate
def half0336Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0337 : Certificate := decoded.getD 9 defaultCertificate
def half0337Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0338 : Certificate := decoded.getD 10 defaultCertificate
def half0338Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0339 : Certificate := decoded.getD 11 defaultCertificate
def half0339Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0340 : Certificate := decoded.getD 12 defaultCertificate
def half0340Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0341 : Certificate := decoded.getD 13 defaultCertificate
def half0341Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0342 : Certificate := decoded.getD 14 defaultCertificate
def half0342Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0343 : Certificate := decoded.getD 15 defaultCertificate
def half0343Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block019.half0328, GramData.Block019.half0328Geometry, half0328, half0328Plan⟩,
  ⟨GramData.Block019.half0329, GramData.Block019.half0329Geometry, half0329, half0329Plan⟩,
  ⟨GramData.Block019.half0330, GramData.Block019.half0330Geometry, half0330, half0330Plan⟩,
  ⟨GramData.Block019.half0331, GramData.Block019.half0331Geometry, half0331, half0331Plan⟩,
  ⟨GramData.Block019.half0332, GramData.Block019.half0332Geometry, half0332, half0332Plan⟩,
  ⟨GramData.Block019.half0333, GramData.Block019.half0333Geometry, half0333, half0333Plan⟩,
  ⟨GramData.Block019.half0334, GramData.Block019.half0334Geometry, half0334, half0334Plan⟩,
  ⟨GramData.Block019.half0335, GramData.Block019.half0335Geometry, half0335, half0335Plan⟩,
  ⟨GramData.Block019.half0336, GramData.Block019.half0336Geometry, half0336, half0336Plan⟩,
  ⟨GramData.Block019.half0337, GramData.Block019.half0337Geometry, half0337, half0337Plan⟩,
  ⟨GramData.Block019.half0338, GramData.Block019.half0338Geometry, half0338, half0338Plan⟩,
  ⟨GramData.Block019.half0339, GramData.Block019.half0339Geometry, half0339, half0339Plan⟩,
  ⟨GramData.Block019.half0340, GramData.Block019.half0340Geometry, half0340, half0340Plan⟩,
  ⟨GramData.Block019.half0341, GramData.Block019.half0341Geometry, half0341, half0341Plan⟩,
  ⟨GramData.Block019.half0342, GramData.Block019.half0342Geometry, half0342, half0342Plan⟩,
  ⟨GramData.Block019.half0343, GramData.Block019.half0343Geometry, half0343, half0343Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0328_checked : Entry.check
    ⟨GramData.Block019.half0328, GramData.Block019.half0328Geometry, half0328, half0328Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0328_check : check GramData.Block019.half0328 GramData.Block019.half0328Geometry half0328 = true :=
  (Bool.and_eq_true_iff.mp half0328_checked).1
theorem half0328_plan_check : HalfRowSemantics.check GramData.Block019.half0328.rows
    GramData.Block019.half0328Geometry HalfCapacityData.lines half0328Plan = true :=
  (Bool.and_eq_true_iff.mp half0328_checked).2

private theorem half0329_checked : Entry.check
    ⟨GramData.Block019.half0329, GramData.Block019.half0329Geometry, half0329, half0329Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0329_check : check GramData.Block019.half0329 GramData.Block019.half0329Geometry half0329 = true :=
  (Bool.and_eq_true_iff.mp half0329_checked).1
theorem half0329_plan_check : HalfRowSemantics.check GramData.Block019.half0329.rows
    GramData.Block019.half0329Geometry HalfCapacityData.lines half0329Plan = true :=
  (Bool.and_eq_true_iff.mp half0329_checked).2

private theorem half0330_checked : Entry.check
    ⟨GramData.Block019.half0330, GramData.Block019.half0330Geometry, half0330, half0330Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0330_check : check GramData.Block019.half0330 GramData.Block019.half0330Geometry half0330 = true :=
  (Bool.and_eq_true_iff.mp half0330_checked).1
theorem half0330_plan_check : HalfRowSemantics.check GramData.Block019.half0330.rows
    GramData.Block019.half0330Geometry HalfCapacityData.lines half0330Plan = true :=
  (Bool.and_eq_true_iff.mp half0330_checked).2

private theorem half0331_checked : Entry.check
    ⟨GramData.Block019.half0331, GramData.Block019.half0331Geometry, half0331, half0331Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0331_check : check GramData.Block019.half0331 GramData.Block019.half0331Geometry half0331 = true :=
  (Bool.and_eq_true_iff.mp half0331_checked).1
theorem half0331_plan_check : HalfRowSemantics.check GramData.Block019.half0331.rows
    GramData.Block019.half0331Geometry HalfCapacityData.lines half0331Plan = true :=
  (Bool.and_eq_true_iff.mp half0331_checked).2

private theorem half0332_checked : Entry.check
    ⟨GramData.Block019.half0332, GramData.Block019.half0332Geometry, half0332, half0332Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0332_check : check GramData.Block019.half0332 GramData.Block019.half0332Geometry half0332 = true :=
  (Bool.and_eq_true_iff.mp half0332_checked).1
theorem half0332_plan_check : HalfRowSemantics.check GramData.Block019.half0332.rows
    GramData.Block019.half0332Geometry HalfCapacityData.lines half0332Plan = true :=
  (Bool.and_eq_true_iff.mp half0332_checked).2

private theorem half0333_checked : Entry.check
    ⟨GramData.Block019.half0333, GramData.Block019.half0333Geometry, half0333, half0333Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0333_check : check GramData.Block019.half0333 GramData.Block019.half0333Geometry half0333 = true :=
  (Bool.and_eq_true_iff.mp half0333_checked).1
theorem half0333_plan_check : HalfRowSemantics.check GramData.Block019.half0333.rows
    GramData.Block019.half0333Geometry HalfCapacityData.lines half0333Plan = true :=
  (Bool.and_eq_true_iff.mp half0333_checked).2

private theorem half0334_checked : Entry.check
    ⟨GramData.Block019.half0334, GramData.Block019.half0334Geometry, half0334, half0334Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0334_check : check GramData.Block019.half0334 GramData.Block019.half0334Geometry half0334 = true :=
  (Bool.and_eq_true_iff.mp half0334_checked).1
theorem half0334_plan_check : HalfRowSemantics.check GramData.Block019.half0334.rows
    GramData.Block019.half0334Geometry HalfCapacityData.lines half0334Plan = true :=
  (Bool.and_eq_true_iff.mp half0334_checked).2

private theorem half0335_checked : Entry.check
    ⟨GramData.Block019.half0335, GramData.Block019.half0335Geometry, half0335, half0335Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0335_check : check GramData.Block019.half0335 GramData.Block019.half0335Geometry half0335 = true :=
  (Bool.and_eq_true_iff.mp half0335_checked).1
theorem half0335_plan_check : HalfRowSemantics.check GramData.Block019.half0335.rows
    GramData.Block019.half0335Geometry HalfCapacityData.lines half0335Plan = true :=
  (Bool.and_eq_true_iff.mp half0335_checked).2

private theorem half0336_checked : Entry.check
    ⟨GramData.Block019.half0336, GramData.Block019.half0336Geometry, half0336, half0336Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0336_check : check GramData.Block019.half0336 GramData.Block019.half0336Geometry half0336 = true :=
  (Bool.and_eq_true_iff.mp half0336_checked).1
theorem half0336_plan_check : HalfRowSemantics.check GramData.Block019.half0336.rows
    GramData.Block019.half0336Geometry HalfCapacityData.lines half0336Plan = true :=
  (Bool.and_eq_true_iff.mp half0336_checked).2

private theorem half0337_checked : Entry.check
    ⟨GramData.Block019.half0337, GramData.Block019.half0337Geometry, half0337, half0337Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0337_check : check GramData.Block019.half0337 GramData.Block019.half0337Geometry half0337 = true :=
  (Bool.and_eq_true_iff.mp half0337_checked).1
theorem half0337_plan_check : HalfRowSemantics.check GramData.Block019.half0337.rows
    GramData.Block019.half0337Geometry HalfCapacityData.lines half0337Plan = true :=
  (Bool.and_eq_true_iff.mp half0337_checked).2

private theorem half0338_checked : Entry.check
    ⟨GramData.Block019.half0338, GramData.Block019.half0338Geometry, half0338, half0338Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0338_check : check GramData.Block019.half0338 GramData.Block019.half0338Geometry half0338 = true :=
  (Bool.and_eq_true_iff.mp half0338_checked).1
theorem half0338_plan_check : HalfRowSemantics.check GramData.Block019.half0338.rows
    GramData.Block019.half0338Geometry HalfCapacityData.lines half0338Plan = true :=
  (Bool.and_eq_true_iff.mp half0338_checked).2

private theorem half0339_checked : Entry.check
    ⟨GramData.Block019.half0339, GramData.Block019.half0339Geometry, half0339, half0339Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0339_check : check GramData.Block019.half0339 GramData.Block019.half0339Geometry half0339 = true :=
  (Bool.and_eq_true_iff.mp half0339_checked).1
theorem half0339_plan_check : HalfRowSemantics.check GramData.Block019.half0339.rows
    GramData.Block019.half0339Geometry HalfCapacityData.lines half0339Plan = true :=
  (Bool.and_eq_true_iff.mp half0339_checked).2

private theorem half0340_checked : Entry.check
    ⟨GramData.Block019.half0340, GramData.Block019.half0340Geometry, half0340, half0340Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0340_check : check GramData.Block019.half0340 GramData.Block019.half0340Geometry half0340 = true :=
  (Bool.and_eq_true_iff.mp half0340_checked).1
theorem half0340_plan_check : HalfRowSemantics.check GramData.Block019.half0340.rows
    GramData.Block019.half0340Geometry HalfCapacityData.lines half0340Plan = true :=
  (Bool.and_eq_true_iff.mp half0340_checked).2

private theorem half0341_checked : Entry.check
    ⟨GramData.Block019.half0341, GramData.Block019.half0341Geometry, half0341, half0341Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0341_check : check GramData.Block019.half0341 GramData.Block019.half0341Geometry half0341 = true :=
  (Bool.and_eq_true_iff.mp half0341_checked).1
theorem half0341_plan_check : HalfRowSemantics.check GramData.Block019.half0341.rows
    GramData.Block019.half0341Geometry HalfCapacityData.lines half0341Plan = true :=
  (Bool.and_eq_true_iff.mp half0341_checked).2

private theorem half0342_checked : Entry.check
    ⟨GramData.Block019.half0342, GramData.Block019.half0342Geometry, half0342, half0342Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0342_check : check GramData.Block019.half0342 GramData.Block019.half0342Geometry half0342 = true :=
  (Bool.and_eq_true_iff.mp half0342_checked).1
theorem half0342_plan_check : HalfRowSemantics.check GramData.Block019.half0342.rows
    GramData.Block019.half0342Geometry HalfCapacityData.lines half0342Plan = true :=
  (Bool.and_eq_true_iff.mp half0342_checked).2

private theorem half0343_checked : Entry.check
    ⟨GramData.Block019.half0343, GramData.Block019.half0343Geometry, half0343, half0343Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0343_check : check GramData.Block019.half0343 GramData.Block019.half0343Geometry half0343 = true :=
  (Bool.and_eq_true_iff.mp half0343_checked).1
theorem half0343_plan_check : HalfRowSemantics.check GramData.Block019.half0343.rows
    GramData.Block019.half0343Geometry HalfCapacityData.lines half0343Plan = true :=
  (Bool.and_eq_true_iff.mp half0343_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block019
