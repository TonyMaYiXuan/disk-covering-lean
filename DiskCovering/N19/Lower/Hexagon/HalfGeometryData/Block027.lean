module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block027
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block027
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block027
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fvqfcm 1 4m3qwy 1 -g8ttoz 1 33k8ci @4,2 d3ece @4,1 1ijikh 0 2essxm 11dth3 1 gi76co 1 -eypl0t 1 71hxej @i,3 -33k8cj 1 @q,2 -4m3qwz @m,3 @4,1 \
@m,3 -6kg99v 1 f6eo01 @m,r -g2x9fl 1 3uzjlf @1u,6 5wk9f @4,1 rfb8y 0 2bcckt 9cnud 1 gjatqw @18,9 @q,2 -3uzjlg @m,3 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 \
76u30 @4,1 r47bk @3o,a @14,4 @32,4 @m,2 @4,1 @m,3 -79xf8i 1 eunuif @m,t @3o,a xl4ik 27l8df @3o,k @m,2 @3o,k @m,a @3o,c 13qo0e 245vsd @3o,k @m,2 @3o,k \
@m,a -fdkc4m 1 6366q0 @1y,5 @4,1 i6381 @4,1 1h2ft3 0 2n5dsp 2l4xlt 1 gc1l78 @m,5"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0456 : Certificate := decoded.getD 0 defaultCertificate
def half0456Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0457 : Certificate := decoded.getD 1 defaultCertificate
def half0457Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0458 : Certificate := decoded.getD 2 defaultCertificate
def half0458Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0459 : Certificate := decoded.getD 3 defaultCertificate
def half0459Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0460 : Certificate := decoded.getD 4 defaultCertificate
def half0460Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0461 : Certificate := decoded.getD 5 defaultCertificate
def half0461Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0462 : Certificate := decoded.getD 6 defaultCertificate
def half0462Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0463 : Certificate := decoded.getD 7 defaultCertificate
def half0463Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0464 : Certificate := decoded.getD 8 defaultCertificate
def half0464Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0465 : Certificate := decoded.getD 9 defaultCertificate
def half0465Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0466 : Certificate := decoded.getD 10 defaultCertificate
def half0466Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0467 : Certificate := decoded.getD 11 defaultCertificate
def half0467Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0468 : Certificate := decoded.getD 12 defaultCertificate
def half0468Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0469 : Certificate := decoded.getD 13 defaultCertificate
def half0469Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0470 : Certificate := decoded.getD 14 defaultCertificate
def half0470Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0471 : Certificate := decoded.getD 15 defaultCertificate
def half0471Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block027.half0456, GramData.Block027.half0456Geometry, half0456, half0456Plan⟩,
  ⟨GramData.Block027.half0457, GramData.Block027.half0457Geometry, half0457, half0457Plan⟩,
  ⟨GramData.Block027.half0458, GramData.Block027.half0458Geometry, half0458, half0458Plan⟩,
  ⟨GramData.Block027.half0459, GramData.Block027.half0459Geometry, half0459, half0459Plan⟩,
  ⟨GramData.Block027.half0460, GramData.Block027.half0460Geometry, half0460, half0460Plan⟩,
  ⟨GramData.Block027.half0461, GramData.Block027.half0461Geometry, half0461, half0461Plan⟩,
  ⟨GramData.Block027.half0462, GramData.Block027.half0462Geometry, half0462, half0462Plan⟩,
  ⟨GramData.Block027.half0463, GramData.Block027.half0463Geometry, half0463, half0463Plan⟩,
  ⟨GramData.Block027.half0464, GramData.Block027.half0464Geometry, half0464, half0464Plan⟩,
  ⟨GramData.Block027.half0465, GramData.Block027.half0465Geometry, half0465, half0465Plan⟩,
  ⟨GramData.Block027.half0466, GramData.Block027.half0466Geometry, half0466, half0466Plan⟩,
  ⟨GramData.Block027.half0467, GramData.Block027.half0467Geometry, half0467, half0467Plan⟩,
  ⟨GramData.Block027.half0468, GramData.Block027.half0468Geometry, half0468, half0468Plan⟩,
  ⟨GramData.Block027.half0469, GramData.Block027.half0469Geometry, half0469, half0469Plan⟩,
  ⟨GramData.Block027.half0470, GramData.Block027.half0470Geometry, half0470, half0470Plan⟩,
  ⟨GramData.Block027.half0471, GramData.Block027.half0471Geometry, half0471, half0471Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0456_checked : Entry.check
    ⟨GramData.Block027.half0456, GramData.Block027.half0456Geometry, half0456, half0456Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0456_check : check GramData.Block027.half0456 GramData.Block027.half0456Geometry half0456 = true :=
  (Bool.and_eq_true_iff.mp half0456_checked).1
theorem half0456_plan_check : HalfRowSemantics.check GramData.Block027.half0456.rows
    GramData.Block027.half0456Geometry HalfCapacityData.lines half0456Plan = true :=
  (Bool.and_eq_true_iff.mp half0456_checked).2

private theorem half0457_checked : Entry.check
    ⟨GramData.Block027.half0457, GramData.Block027.half0457Geometry, half0457, half0457Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0457_check : check GramData.Block027.half0457 GramData.Block027.half0457Geometry half0457 = true :=
  (Bool.and_eq_true_iff.mp half0457_checked).1
theorem half0457_plan_check : HalfRowSemantics.check GramData.Block027.half0457.rows
    GramData.Block027.half0457Geometry HalfCapacityData.lines half0457Plan = true :=
  (Bool.and_eq_true_iff.mp half0457_checked).2

private theorem half0458_checked : Entry.check
    ⟨GramData.Block027.half0458, GramData.Block027.half0458Geometry, half0458, half0458Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0458_check : check GramData.Block027.half0458 GramData.Block027.half0458Geometry half0458 = true :=
  (Bool.and_eq_true_iff.mp half0458_checked).1
theorem half0458_plan_check : HalfRowSemantics.check GramData.Block027.half0458.rows
    GramData.Block027.half0458Geometry HalfCapacityData.lines half0458Plan = true :=
  (Bool.and_eq_true_iff.mp half0458_checked).2

private theorem half0459_checked : Entry.check
    ⟨GramData.Block027.half0459, GramData.Block027.half0459Geometry, half0459, half0459Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0459_check : check GramData.Block027.half0459 GramData.Block027.half0459Geometry half0459 = true :=
  (Bool.and_eq_true_iff.mp half0459_checked).1
theorem half0459_plan_check : HalfRowSemantics.check GramData.Block027.half0459.rows
    GramData.Block027.half0459Geometry HalfCapacityData.lines half0459Plan = true :=
  (Bool.and_eq_true_iff.mp half0459_checked).2

private theorem half0460_checked : Entry.check
    ⟨GramData.Block027.half0460, GramData.Block027.half0460Geometry, half0460, half0460Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0460_check : check GramData.Block027.half0460 GramData.Block027.half0460Geometry half0460 = true :=
  (Bool.and_eq_true_iff.mp half0460_checked).1
theorem half0460_plan_check : HalfRowSemantics.check GramData.Block027.half0460.rows
    GramData.Block027.half0460Geometry HalfCapacityData.lines half0460Plan = true :=
  (Bool.and_eq_true_iff.mp half0460_checked).2

private theorem half0461_checked : Entry.check
    ⟨GramData.Block027.half0461, GramData.Block027.half0461Geometry, half0461, half0461Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0461_check : check GramData.Block027.half0461 GramData.Block027.half0461Geometry half0461 = true :=
  (Bool.and_eq_true_iff.mp half0461_checked).1
theorem half0461_plan_check : HalfRowSemantics.check GramData.Block027.half0461.rows
    GramData.Block027.half0461Geometry HalfCapacityData.lines half0461Plan = true :=
  (Bool.and_eq_true_iff.mp half0461_checked).2

private theorem half0462_checked : Entry.check
    ⟨GramData.Block027.half0462, GramData.Block027.half0462Geometry, half0462, half0462Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0462_check : check GramData.Block027.half0462 GramData.Block027.half0462Geometry half0462 = true :=
  (Bool.and_eq_true_iff.mp half0462_checked).1
theorem half0462_plan_check : HalfRowSemantics.check GramData.Block027.half0462.rows
    GramData.Block027.half0462Geometry HalfCapacityData.lines half0462Plan = true :=
  (Bool.and_eq_true_iff.mp half0462_checked).2

private theorem half0463_checked : Entry.check
    ⟨GramData.Block027.half0463, GramData.Block027.half0463Geometry, half0463, half0463Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0463_check : check GramData.Block027.half0463 GramData.Block027.half0463Geometry half0463 = true :=
  (Bool.and_eq_true_iff.mp half0463_checked).1
theorem half0463_plan_check : HalfRowSemantics.check GramData.Block027.half0463.rows
    GramData.Block027.half0463Geometry HalfCapacityData.lines half0463Plan = true :=
  (Bool.and_eq_true_iff.mp half0463_checked).2

private theorem half0464_checked : Entry.check
    ⟨GramData.Block027.half0464, GramData.Block027.half0464Geometry, half0464, half0464Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0464_check : check GramData.Block027.half0464 GramData.Block027.half0464Geometry half0464 = true :=
  (Bool.and_eq_true_iff.mp half0464_checked).1
theorem half0464_plan_check : HalfRowSemantics.check GramData.Block027.half0464.rows
    GramData.Block027.half0464Geometry HalfCapacityData.lines half0464Plan = true :=
  (Bool.and_eq_true_iff.mp half0464_checked).2

private theorem half0465_checked : Entry.check
    ⟨GramData.Block027.half0465, GramData.Block027.half0465Geometry, half0465, half0465Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0465_check : check GramData.Block027.half0465 GramData.Block027.half0465Geometry half0465 = true :=
  (Bool.and_eq_true_iff.mp half0465_checked).1
theorem half0465_plan_check : HalfRowSemantics.check GramData.Block027.half0465.rows
    GramData.Block027.half0465Geometry HalfCapacityData.lines half0465Plan = true :=
  (Bool.and_eq_true_iff.mp half0465_checked).2

private theorem half0466_checked : Entry.check
    ⟨GramData.Block027.half0466, GramData.Block027.half0466Geometry, half0466, half0466Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0466_check : check GramData.Block027.half0466 GramData.Block027.half0466Geometry half0466 = true :=
  (Bool.and_eq_true_iff.mp half0466_checked).1
theorem half0466_plan_check : HalfRowSemantics.check GramData.Block027.half0466.rows
    GramData.Block027.half0466Geometry HalfCapacityData.lines half0466Plan = true :=
  (Bool.and_eq_true_iff.mp half0466_checked).2

private theorem half0467_checked : Entry.check
    ⟨GramData.Block027.half0467, GramData.Block027.half0467Geometry, half0467, half0467Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0467_check : check GramData.Block027.half0467 GramData.Block027.half0467Geometry half0467 = true :=
  (Bool.and_eq_true_iff.mp half0467_checked).1
theorem half0467_plan_check : HalfRowSemantics.check GramData.Block027.half0467.rows
    GramData.Block027.half0467Geometry HalfCapacityData.lines half0467Plan = true :=
  (Bool.and_eq_true_iff.mp half0467_checked).2

private theorem half0468_checked : Entry.check
    ⟨GramData.Block027.half0468, GramData.Block027.half0468Geometry, half0468, half0468Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0468_check : check GramData.Block027.half0468 GramData.Block027.half0468Geometry half0468 = true :=
  (Bool.and_eq_true_iff.mp half0468_checked).1
theorem half0468_plan_check : HalfRowSemantics.check GramData.Block027.half0468.rows
    GramData.Block027.half0468Geometry HalfCapacityData.lines half0468Plan = true :=
  (Bool.and_eq_true_iff.mp half0468_checked).2

private theorem half0469_checked : Entry.check
    ⟨GramData.Block027.half0469, GramData.Block027.half0469Geometry, half0469, half0469Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0469_check : check GramData.Block027.half0469 GramData.Block027.half0469Geometry half0469 = true :=
  (Bool.and_eq_true_iff.mp half0469_checked).1
theorem half0469_plan_check : HalfRowSemantics.check GramData.Block027.half0469.rows
    GramData.Block027.half0469Geometry HalfCapacityData.lines half0469Plan = true :=
  (Bool.and_eq_true_iff.mp half0469_checked).2

private theorem half0470_checked : Entry.check
    ⟨GramData.Block027.half0470, GramData.Block027.half0470Geometry, half0470, half0470Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0470_check : check GramData.Block027.half0470 GramData.Block027.half0470Geometry half0470 = true :=
  (Bool.and_eq_true_iff.mp half0470_checked).1
theorem half0470_plan_check : HalfRowSemantics.check GramData.Block027.half0470.rows
    GramData.Block027.half0470Geometry HalfCapacityData.lines half0470Plan = true :=
  (Bool.and_eq_true_iff.mp half0470_checked).2

private theorem half0471_checked : Entry.check
    ⟨GramData.Block027.half0471, GramData.Block027.half0471Geometry, half0471, half0471Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0471_check : check GramData.Block027.half0471 GramData.Block027.half0471Geometry half0471 = true :=
  (Bool.and_eq_true_iff.mp half0471_checked).1
theorem half0471_plan_check : HalfRowSemantics.check GramData.Block027.half0471.rows
    GramData.Block027.half0471Geometry HalfCapacityData.lines half0471Plan = true :=
  (Bool.and_eq_true_iff.mp half0471_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block027
