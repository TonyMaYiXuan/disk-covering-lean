module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block020
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block020
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block020
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -gipocz 1 -s1nkj 1 -ggqcj1 1 -1k12fu 1 @8,1 1zbtz @4,1 rzevc 0 24e9mc -4d3pqy 1 fy9t9m 1 -eypl0t 1 71hxej @e,2 1 s1nki 1 -gjdgxt 2 -1 2 @4,1 \
nskv -1 s1nkk i96re 2gt7pz -2ud1cd 1 gaib7y @m,5 @i,4 @1c,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r @2c,2 1k12ft @1y,5 @2g,2 s1nki rzevc jk7r1 2ga57o \
-22mbqq 1 geoglp @2g,7 @32,a @m,2 @32,a @m,k -g8ttoz 1 33k8ci @1y,5 @4,1 7wiu3 @4,1 1jj5wq 0 xl4im -ip8p4 1 gj2w74 @2g,7 @14,2 @q,2 -33k8cj @m,3 @4,1 \
@m,3 -53zb1f 1 fq8fwk @m,r -gdfn56 1 2bw033 @1u,6 3apdw @4,1 ruxnb 0 263gus -1apnfc 1 ghjec5 @18,9 @q,2 -2bw034 @m,3 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 \
@4,1 4ltg8 @4,1 ro89g 0 28fcd1 @3o,8 @14,4 @32,4 @m,2 @4,1 @m,3 -5ug6xo 1 fgxt8e @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0344 : Certificate := decoded.getD 0 defaultCertificate
def half0344Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0345 : Certificate := decoded.getD 1 defaultCertificate
def half0345Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0346 : Certificate := decoded.getD 2 defaultCertificate
def half0346Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0347 : Certificate := decoded.getD 3 defaultCertificate
def half0347Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0348 : Certificate := decoded.getD 4 defaultCertificate
def half0348Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0349 : Certificate := decoded.getD 5 defaultCertificate
def half0349Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0350 : Certificate := decoded.getD 6 defaultCertificate
def half0350Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0351 : Certificate := decoded.getD 7 defaultCertificate
def half0351Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0352 : Certificate := decoded.getD 8 defaultCertificate
def half0352Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0353 : Certificate := decoded.getD 9 defaultCertificate
def half0353Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0354 : Certificate := decoded.getD 10 defaultCertificate
def half0354Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0355 : Certificate := decoded.getD 11 defaultCertificate
def half0355Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0356 : Certificate := decoded.getD 12 defaultCertificate
def half0356Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0357 : Certificate := decoded.getD 13 defaultCertificate
def half0357Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0358 : Certificate := decoded.getD 14 defaultCertificate
def half0358Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0359 : Certificate := decoded.getD 15 defaultCertificate
def half0359Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block020.half0344, GramData.Block020.half0344Geometry, half0344, half0344Plan⟩,
  ⟨GramData.Block020.half0345, GramData.Block020.half0345Geometry, half0345, half0345Plan⟩,
  ⟨GramData.Block020.half0346, GramData.Block020.half0346Geometry, half0346, half0346Plan⟩,
  ⟨GramData.Block020.half0347, GramData.Block020.half0347Geometry, half0347, half0347Plan⟩,
  ⟨GramData.Block020.half0348, GramData.Block020.half0348Geometry, half0348, half0348Plan⟩,
  ⟨GramData.Block020.half0349, GramData.Block020.half0349Geometry, half0349, half0349Plan⟩,
  ⟨GramData.Block020.half0350, GramData.Block020.half0350Geometry, half0350, half0350Plan⟩,
  ⟨GramData.Block020.half0351, GramData.Block020.half0351Geometry, half0351, half0351Plan⟩,
  ⟨GramData.Block020.half0352, GramData.Block020.half0352Geometry, half0352, half0352Plan⟩,
  ⟨GramData.Block020.half0353, GramData.Block020.half0353Geometry, half0353, half0353Plan⟩,
  ⟨GramData.Block020.half0354, GramData.Block020.half0354Geometry, half0354, half0354Plan⟩,
  ⟨GramData.Block020.half0355, GramData.Block020.half0355Geometry, half0355, half0355Plan⟩,
  ⟨GramData.Block020.half0356, GramData.Block020.half0356Geometry, half0356, half0356Plan⟩,
  ⟨GramData.Block020.half0357, GramData.Block020.half0357Geometry, half0357, half0357Plan⟩,
  ⟨GramData.Block020.half0358, GramData.Block020.half0358Geometry, half0358, half0358Plan⟩,
  ⟨GramData.Block020.half0359, GramData.Block020.half0359Geometry, half0359, half0359Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0344_checked : Entry.check
    ⟨GramData.Block020.half0344, GramData.Block020.half0344Geometry, half0344, half0344Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0344_check : check GramData.Block020.half0344 GramData.Block020.half0344Geometry half0344 = true :=
  (Bool.and_eq_true_iff.mp half0344_checked).1
theorem half0344_plan_check : HalfRowSemantics.check GramData.Block020.half0344.rows
    GramData.Block020.half0344Geometry HalfCapacityData.lines half0344Plan = true :=
  (Bool.and_eq_true_iff.mp half0344_checked).2

private theorem half0345_checked : Entry.check
    ⟨GramData.Block020.half0345, GramData.Block020.half0345Geometry, half0345, half0345Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0345_check : check GramData.Block020.half0345 GramData.Block020.half0345Geometry half0345 = true :=
  (Bool.and_eq_true_iff.mp half0345_checked).1
theorem half0345_plan_check : HalfRowSemantics.check GramData.Block020.half0345.rows
    GramData.Block020.half0345Geometry HalfCapacityData.lines half0345Plan = true :=
  (Bool.and_eq_true_iff.mp half0345_checked).2

private theorem half0346_checked : Entry.check
    ⟨GramData.Block020.half0346, GramData.Block020.half0346Geometry, half0346, half0346Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0346_check : check GramData.Block020.half0346 GramData.Block020.half0346Geometry half0346 = true :=
  (Bool.and_eq_true_iff.mp half0346_checked).1
theorem half0346_plan_check : HalfRowSemantics.check GramData.Block020.half0346.rows
    GramData.Block020.half0346Geometry HalfCapacityData.lines half0346Plan = true :=
  (Bool.and_eq_true_iff.mp half0346_checked).2

private theorem half0347_checked : Entry.check
    ⟨GramData.Block020.half0347, GramData.Block020.half0347Geometry, half0347, half0347Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0347_check : check GramData.Block020.half0347 GramData.Block020.half0347Geometry half0347 = true :=
  (Bool.and_eq_true_iff.mp half0347_checked).1
theorem half0347_plan_check : HalfRowSemantics.check GramData.Block020.half0347.rows
    GramData.Block020.half0347Geometry HalfCapacityData.lines half0347Plan = true :=
  (Bool.and_eq_true_iff.mp half0347_checked).2

private theorem half0348_checked : Entry.check
    ⟨GramData.Block020.half0348, GramData.Block020.half0348Geometry, half0348, half0348Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0348_check : check GramData.Block020.half0348 GramData.Block020.half0348Geometry half0348 = true :=
  (Bool.and_eq_true_iff.mp half0348_checked).1
theorem half0348_plan_check : HalfRowSemantics.check GramData.Block020.half0348.rows
    GramData.Block020.half0348Geometry HalfCapacityData.lines half0348Plan = true :=
  (Bool.and_eq_true_iff.mp half0348_checked).2

private theorem half0349_checked : Entry.check
    ⟨GramData.Block020.half0349, GramData.Block020.half0349Geometry, half0349, half0349Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0349_check : check GramData.Block020.half0349 GramData.Block020.half0349Geometry half0349 = true :=
  (Bool.and_eq_true_iff.mp half0349_checked).1
theorem half0349_plan_check : HalfRowSemantics.check GramData.Block020.half0349.rows
    GramData.Block020.half0349Geometry HalfCapacityData.lines half0349Plan = true :=
  (Bool.and_eq_true_iff.mp half0349_checked).2

private theorem half0350_checked : Entry.check
    ⟨GramData.Block020.half0350, GramData.Block020.half0350Geometry, half0350, half0350Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0350_check : check GramData.Block020.half0350 GramData.Block020.half0350Geometry half0350 = true :=
  (Bool.and_eq_true_iff.mp half0350_checked).1
theorem half0350_plan_check : HalfRowSemantics.check GramData.Block020.half0350.rows
    GramData.Block020.half0350Geometry HalfCapacityData.lines half0350Plan = true :=
  (Bool.and_eq_true_iff.mp half0350_checked).2

private theorem half0351_checked : Entry.check
    ⟨GramData.Block020.half0351, GramData.Block020.half0351Geometry, half0351, half0351Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0351_check : check GramData.Block020.half0351 GramData.Block020.half0351Geometry half0351 = true :=
  (Bool.and_eq_true_iff.mp half0351_checked).1
theorem half0351_plan_check : HalfRowSemantics.check GramData.Block020.half0351.rows
    GramData.Block020.half0351Geometry HalfCapacityData.lines half0351Plan = true :=
  (Bool.and_eq_true_iff.mp half0351_checked).2

private theorem half0352_checked : Entry.check
    ⟨GramData.Block020.half0352, GramData.Block020.half0352Geometry, half0352, half0352Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0352_check : check GramData.Block020.half0352 GramData.Block020.half0352Geometry half0352 = true :=
  (Bool.and_eq_true_iff.mp half0352_checked).1
theorem half0352_plan_check : HalfRowSemantics.check GramData.Block020.half0352.rows
    GramData.Block020.half0352Geometry HalfCapacityData.lines half0352Plan = true :=
  (Bool.and_eq_true_iff.mp half0352_checked).2

private theorem half0353_checked : Entry.check
    ⟨GramData.Block020.half0353, GramData.Block020.half0353Geometry, half0353, half0353Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0353_check : check GramData.Block020.half0353 GramData.Block020.half0353Geometry half0353 = true :=
  (Bool.and_eq_true_iff.mp half0353_checked).1
theorem half0353_plan_check : HalfRowSemantics.check GramData.Block020.half0353.rows
    GramData.Block020.half0353Geometry HalfCapacityData.lines half0353Plan = true :=
  (Bool.and_eq_true_iff.mp half0353_checked).2

private theorem half0354_checked : Entry.check
    ⟨GramData.Block020.half0354, GramData.Block020.half0354Geometry, half0354, half0354Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0354_check : check GramData.Block020.half0354 GramData.Block020.half0354Geometry half0354 = true :=
  (Bool.and_eq_true_iff.mp half0354_checked).1
theorem half0354_plan_check : HalfRowSemantics.check GramData.Block020.half0354.rows
    GramData.Block020.half0354Geometry HalfCapacityData.lines half0354Plan = true :=
  (Bool.and_eq_true_iff.mp half0354_checked).2

private theorem half0355_checked : Entry.check
    ⟨GramData.Block020.half0355, GramData.Block020.half0355Geometry, half0355, half0355Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0355_check : check GramData.Block020.half0355 GramData.Block020.half0355Geometry half0355 = true :=
  (Bool.and_eq_true_iff.mp half0355_checked).1
theorem half0355_plan_check : HalfRowSemantics.check GramData.Block020.half0355.rows
    GramData.Block020.half0355Geometry HalfCapacityData.lines half0355Plan = true :=
  (Bool.and_eq_true_iff.mp half0355_checked).2

private theorem half0356_checked : Entry.check
    ⟨GramData.Block020.half0356, GramData.Block020.half0356Geometry, half0356, half0356Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0356_check : check GramData.Block020.half0356 GramData.Block020.half0356Geometry half0356 = true :=
  (Bool.and_eq_true_iff.mp half0356_checked).1
theorem half0356_plan_check : HalfRowSemantics.check GramData.Block020.half0356.rows
    GramData.Block020.half0356Geometry HalfCapacityData.lines half0356Plan = true :=
  (Bool.and_eq_true_iff.mp half0356_checked).2

private theorem half0357_checked : Entry.check
    ⟨GramData.Block020.half0357, GramData.Block020.half0357Geometry, half0357, half0357Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0357_check : check GramData.Block020.half0357 GramData.Block020.half0357Geometry half0357 = true :=
  (Bool.and_eq_true_iff.mp half0357_checked).1
theorem half0357_plan_check : HalfRowSemantics.check GramData.Block020.half0357.rows
    GramData.Block020.half0357Geometry HalfCapacityData.lines half0357Plan = true :=
  (Bool.and_eq_true_iff.mp half0357_checked).2

private theorem half0358_checked : Entry.check
    ⟨GramData.Block020.half0358, GramData.Block020.half0358Geometry, half0358, half0358Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0358_check : check GramData.Block020.half0358 GramData.Block020.half0358Geometry half0358 = true :=
  (Bool.and_eq_true_iff.mp half0358_checked).1
theorem half0358_plan_check : HalfRowSemantics.check GramData.Block020.half0358.rows
    GramData.Block020.half0358Geometry HalfCapacityData.lines half0358Plan = true :=
  (Bool.and_eq_true_iff.mp half0358_checked).2

private theorem half0359_checked : Entry.check
    ⟨GramData.Block020.half0359, GramData.Block020.half0359Geometry, half0359, half0359Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0359_check : check GramData.Block020.half0359 GramData.Block020.half0359Geometry half0359 = true :=
  (Bool.and_eq_true_iff.mp half0359_checked).1
theorem half0359_plan_check : HalfRowSemantics.check GramData.Block020.half0359.rows
    GramData.Block020.half0359Geometry HalfCapacityData.lines half0359Plan = true :=
  (Bool.and_eq_true_iff.mp half0359_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block020
