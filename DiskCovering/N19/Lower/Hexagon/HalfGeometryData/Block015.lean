module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block015
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block015
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block015
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g8ttoz 1 33k8ci 1 -gjdgxt 2 -1 2 @4,1 ajn8v -1 33k8ck i96re 56csi3 -ip8p4 1 gj2w74 1 -eypl0t 1 71hxej @i,5 @q,2 -33k8cj @8,2 ajn8v @4,1 @m,3 \
-3lvkei 1 g51a6x @m,r -fvqfcm 1 4m3qwy 1 @1y,4 @4,1 d3ece @4,1 1ijikh 0 37dry5 11dth3 1 gi76co @m,5 @14,4 @q,2 -4m3qwz @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 \
@m,r -fdkc4m 1 6366q0 @1y,5 @4,1 i6381 @4,1 1h2ft3 0 3drond 2l4xlt 1 gc1l78 @2g,7 @14,2 @q,2 -6366q1 @m,3 @4,1 @m,3 -7ytnij 1 ehqak8 @m,t @3o,a x8i53 \
3mrd4c @3o,k @m,2 @3o,k @m,a @3o,c 19md27 3fn884 @3o,k @m,2 @3o,k @m,a @1u,4 @3o,5 v9hke @4,1 2zlydj wlqwh 4zurg3 @1u,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0261 : Certificate := decoded.getD 0 defaultCertificate
def half0261Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0262 : Certificate := decoded.getD 1 defaultCertificate
def half0262Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0263 : Certificate := decoded.getD 2 defaultCertificate
def half0263Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0264 : Certificate := decoded.getD 3 defaultCertificate
def half0264Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0265 : Certificate := decoded.getD 4 defaultCertificate
def half0265Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0266 : Certificate := decoded.getD 5 defaultCertificate
def half0266Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0267 : Certificate := decoded.getD 6 defaultCertificate
def half0267Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0268 : Certificate := decoded.getD 7 defaultCertificate
def half0268Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0269 : Certificate := decoded.getD 8 defaultCertificate
def half0269Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0270 : Certificate := decoded.getD 9 defaultCertificate
def half0270Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0271 : Certificate := decoded.getD 10 defaultCertificate
def half0271Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0272 : Certificate := decoded.getD 11 defaultCertificate
def half0272Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0273 : Certificate := decoded.getD 12 defaultCertificate
def half0273Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0274 : Certificate := decoded.getD 13 defaultCertificate
def half0274Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0275 : Certificate := decoded.getD 14 defaultCertificate
def half0275Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0276 : Certificate := decoded.getD 15 defaultCertificate
def half0276Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block015.half0261, GramData.Block015.half0261Geometry, half0261, half0261Plan⟩,
  ⟨GramData.Block015.half0262, GramData.Block015.half0262Geometry, half0262, half0262Plan⟩,
  ⟨GramData.Block015.half0263, GramData.Block015.half0263Geometry, half0263, half0263Plan⟩,
  ⟨GramData.Block015.half0264, GramData.Block015.half0264Geometry, half0264, half0264Plan⟩,
  ⟨GramData.Block015.half0265, GramData.Block015.half0265Geometry, half0265, half0265Plan⟩,
  ⟨GramData.Block015.half0266, GramData.Block015.half0266Geometry, half0266, half0266Plan⟩,
  ⟨GramData.Block015.half0267, GramData.Block015.half0267Geometry, half0267, half0267Plan⟩,
  ⟨GramData.Block015.half0268, GramData.Block015.half0268Geometry, half0268, half0268Plan⟩,
  ⟨GramData.Block015.half0269, GramData.Block015.half0269Geometry, half0269, half0269Plan⟩,
  ⟨GramData.Block015.half0270, GramData.Block015.half0270Geometry, half0270, half0270Plan⟩,
  ⟨GramData.Block015.half0271, GramData.Block015.half0271Geometry, half0271, half0271Plan⟩,
  ⟨GramData.Block015.half0272, GramData.Block015.half0272Geometry, half0272, half0272Plan⟩,
  ⟨GramData.Block015.half0273, GramData.Block015.half0273Geometry, half0273, half0273Plan⟩,
  ⟨GramData.Block015.half0274, GramData.Block015.half0274Geometry, half0274, half0274Plan⟩,
  ⟨GramData.Block015.half0275, GramData.Block015.half0275Geometry, half0275, half0275Plan⟩,
  ⟨GramData.Block015.half0276, GramData.Block015.half0276Geometry, half0276, half0276Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0261_checked : Entry.check
    ⟨GramData.Block015.half0261, GramData.Block015.half0261Geometry, half0261, half0261Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0261_check : check GramData.Block015.half0261 GramData.Block015.half0261Geometry half0261 = true :=
  (Bool.and_eq_true_iff.mp half0261_checked).1
theorem half0261_plan_check : HalfRowSemantics.check GramData.Block015.half0261.rows
    GramData.Block015.half0261Geometry HalfCapacityData.lines half0261Plan = true :=
  (Bool.and_eq_true_iff.mp half0261_checked).2

private theorem half0262_checked : Entry.check
    ⟨GramData.Block015.half0262, GramData.Block015.half0262Geometry, half0262, half0262Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0262_check : check GramData.Block015.half0262 GramData.Block015.half0262Geometry half0262 = true :=
  (Bool.and_eq_true_iff.mp half0262_checked).1
theorem half0262_plan_check : HalfRowSemantics.check GramData.Block015.half0262.rows
    GramData.Block015.half0262Geometry HalfCapacityData.lines half0262Plan = true :=
  (Bool.and_eq_true_iff.mp half0262_checked).2

private theorem half0263_checked : Entry.check
    ⟨GramData.Block015.half0263, GramData.Block015.half0263Geometry, half0263, half0263Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0263_check : check GramData.Block015.half0263 GramData.Block015.half0263Geometry half0263 = true :=
  (Bool.and_eq_true_iff.mp half0263_checked).1
theorem half0263_plan_check : HalfRowSemantics.check GramData.Block015.half0263.rows
    GramData.Block015.half0263Geometry HalfCapacityData.lines half0263Plan = true :=
  (Bool.and_eq_true_iff.mp half0263_checked).2

private theorem half0264_checked : Entry.check
    ⟨GramData.Block015.half0264, GramData.Block015.half0264Geometry, half0264, half0264Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0264_check : check GramData.Block015.half0264 GramData.Block015.half0264Geometry half0264 = true :=
  (Bool.and_eq_true_iff.mp half0264_checked).1
theorem half0264_plan_check : HalfRowSemantics.check GramData.Block015.half0264.rows
    GramData.Block015.half0264Geometry HalfCapacityData.lines half0264Plan = true :=
  (Bool.and_eq_true_iff.mp half0264_checked).2

private theorem half0265_checked : Entry.check
    ⟨GramData.Block015.half0265, GramData.Block015.half0265Geometry, half0265, half0265Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0265_check : check GramData.Block015.half0265 GramData.Block015.half0265Geometry half0265 = true :=
  (Bool.and_eq_true_iff.mp half0265_checked).1
theorem half0265_plan_check : HalfRowSemantics.check GramData.Block015.half0265.rows
    GramData.Block015.half0265Geometry HalfCapacityData.lines half0265Plan = true :=
  (Bool.and_eq_true_iff.mp half0265_checked).2

private theorem half0266_checked : Entry.check
    ⟨GramData.Block015.half0266, GramData.Block015.half0266Geometry, half0266, half0266Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0266_check : check GramData.Block015.half0266 GramData.Block015.half0266Geometry half0266 = true :=
  (Bool.and_eq_true_iff.mp half0266_checked).1
theorem half0266_plan_check : HalfRowSemantics.check GramData.Block015.half0266.rows
    GramData.Block015.half0266Geometry HalfCapacityData.lines half0266Plan = true :=
  (Bool.and_eq_true_iff.mp half0266_checked).2

private theorem half0267_checked : Entry.check
    ⟨GramData.Block015.half0267, GramData.Block015.half0267Geometry, half0267, half0267Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0267_check : check GramData.Block015.half0267 GramData.Block015.half0267Geometry half0267 = true :=
  (Bool.and_eq_true_iff.mp half0267_checked).1
theorem half0267_plan_check : HalfRowSemantics.check GramData.Block015.half0267.rows
    GramData.Block015.half0267Geometry HalfCapacityData.lines half0267Plan = true :=
  (Bool.and_eq_true_iff.mp half0267_checked).2

private theorem half0268_checked : Entry.check
    ⟨GramData.Block015.half0268, GramData.Block015.half0268Geometry, half0268, half0268Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0268_check : check GramData.Block015.half0268 GramData.Block015.half0268Geometry half0268 = true :=
  (Bool.and_eq_true_iff.mp half0268_checked).1
theorem half0268_plan_check : HalfRowSemantics.check GramData.Block015.half0268.rows
    GramData.Block015.half0268Geometry HalfCapacityData.lines half0268Plan = true :=
  (Bool.and_eq_true_iff.mp half0268_checked).2

private theorem half0269_checked : Entry.check
    ⟨GramData.Block015.half0269, GramData.Block015.half0269Geometry, half0269, half0269Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0269_check : check GramData.Block015.half0269 GramData.Block015.half0269Geometry half0269 = true :=
  (Bool.and_eq_true_iff.mp half0269_checked).1
theorem half0269_plan_check : HalfRowSemantics.check GramData.Block015.half0269.rows
    GramData.Block015.half0269Geometry HalfCapacityData.lines half0269Plan = true :=
  (Bool.and_eq_true_iff.mp half0269_checked).2

private theorem half0270_checked : Entry.check
    ⟨GramData.Block015.half0270, GramData.Block015.half0270Geometry, half0270, half0270Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0270_check : check GramData.Block015.half0270 GramData.Block015.half0270Geometry half0270 = true :=
  (Bool.and_eq_true_iff.mp half0270_checked).1
theorem half0270_plan_check : HalfRowSemantics.check GramData.Block015.half0270.rows
    GramData.Block015.half0270Geometry HalfCapacityData.lines half0270Plan = true :=
  (Bool.and_eq_true_iff.mp half0270_checked).2

private theorem half0271_checked : Entry.check
    ⟨GramData.Block015.half0271, GramData.Block015.half0271Geometry, half0271, half0271Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0271_check : check GramData.Block015.half0271 GramData.Block015.half0271Geometry half0271 = true :=
  (Bool.and_eq_true_iff.mp half0271_checked).1
theorem half0271_plan_check : HalfRowSemantics.check GramData.Block015.half0271.rows
    GramData.Block015.half0271Geometry HalfCapacityData.lines half0271Plan = true :=
  (Bool.and_eq_true_iff.mp half0271_checked).2

private theorem half0272_checked : Entry.check
    ⟨GramData.Block015.half0272, GramData.Block015.half0272Geometry, half0272, half0272Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0272_check : check GramData.Block015.half0272 GramData.Block015.half0272Geometry half0272 = true :=
  (Bool.and_eq_true_iff.mp half0272_checked).1
theorem half0272_plan_check : HalfRowSemantics.check GramData.Block015.half0272.rows
    GramData.Block015.half0272Geometry HalfCapacityData.lines half0272Plan = true :=
  (Bool.and_eq_true_iff.mp half0272_checked).2

private theorem half0273_checked : Entry.check
    ⟨GramData.Block015.half0273, GramData.Block015.half0273Geometry, half0273, half0273Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0273_check : check GramData.Block015.half0273 GramData.Block015.half0273Geometry half0273 = true :=
  (Bool.and_eq_true_iff.mp half0273_checked).1
theorem half0273_plan_check : HalfRowSemantics.check GramData.Block015.half0273.rows
    GramData.Block015.half0273Geometry HalfCapacityData.lines half0273Plan = true :=
  (Bool.and_eq_true_iff.mp half0273_checked).2

private theorem half0274_checked : Entry.check
    ⟨GramData.Block015.half0274, GramData.Block015.half0274Geometry, half0274, half0274Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0274_check : check GramData.Block015.half0274 GramData.Block015.half0274Geometry half0274 = true :=
  (Bool.and_eq_true_iff.mp half0274_checked).1
theorem half0274_plan_check : HalfRowSemantics.check GramData.Block015.half0274.rows
    GramData.Block015.half0274Geometry HalfCapacityData.lines half0274Plan = true :=
  (Bool.and_eq_true_iff.mp half0274_checked).2

private theorem half0275_checked : Entry.check
    ⟨GramData.Block015.half0275, GramData.Block015.half0275Geometry, half0275, half0275Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0275_check : check GramData.Block015.half0275 GramData.Block015.half0275Geometry half0275 = true :=
  (Bool.and_eq_true_iff.mp half0275_checked).1
theorem half0275_plan_check : HalfRowSemantics.check GramData.Block015.half0275.rows
    GramData.Block015.half0275Geometry HalfCapacityData.lines half0275Plan = true :=
  (Bool.and_eq_true_iff.mp half0275_checked).2

private theorem half0276_checked : Entry.check
    ⟨GramData.Block015.half0276, GramData.Block015.half0276Geometry, half0276, half0276Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0276_check : check GramData.Block015.half0276 GramData.Block015.half0276Geometry half0276 = true :=
  (Bool.and_eq_true_iff.mp half0276_checked).1
theorem half0276_plan_check : HalfRowSemantics.check GramData.Block015.half0276.rows
    GramData.Block015.half0276Geometry HalfCapacityData.lines half0276Plan = true :=
  (Bool.and_eq_true_iff.mp half0276_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block015
