module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block026
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block026
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block026
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -ggqcj1 1 -1k12fu 1 -g8ttoz 1 -33k8cj 1 @8,1 7wiu3 @4,1 1jj5wq 24dxcy 1oa8vs -53zb1f 1 fq8fwk 1 -eypl0t 1 71hxej @i,3 33k8ci @i,2 1 1k12ft \
@m,3 @4,1 @m,1 2zu82k 1gggo9 -ip8p4 1 gj2w74 @m,5 @18,c @m,2 @18,8 @m,o @1q,2 -gjdgxt 2 -1 2 @4,1 2n4et -1 1k12fv 2yt1uz 2nvy3h -22mbqq 1 geoglp @m,5 \
@i,4 @1c,4 @m,2 @4,1 @m,3 -3lvkei 1 g51a6x @m,r @3o,c 2zucyn 22yvxd @3o,k @m,2 @3o,k @m,a @1u,c 3q2ca4 1yrdxe @1u,k @m,2 @1u,k @m,a -fvqfcm 1 4m3qwy \
@1y,5 @4,1 d3ece @4,1 1ijikh 0 1a7er0 11dth3 1 gi76co @2g,7 @14,2 @q,2 -4m3qwz @m,3 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0440 : Certificate := decoded.getD 0 defaultCertificate
def half0440Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0441 : Certificate := decoded.getD 1 defaultCertificate
def half0441Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0442 : Certificate := decoded.getD 2 defaultCertificate
def half0442Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0443 : Certificate := decoded.getD 3 defaultCertificate
def half0443Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0444 : Certificate := decoded.getD 4 defaultCertificate
def half0444Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0445 : Certificate := decoded.getD 5 defaultCertificate
def half0445Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0446 : Certificate := decoded.getD 6 defaultCertificate
def half0446Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0447 : Certificate := decoded.getD 7 defaultCertificate
def half0447Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0448 : Certificate := decoded.getD 8 defaultCertificate
def half0448Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0449 : Certificate := decoded.getD 9 defaultCertificate
def half0449Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0450 : Certificate := decoded.getD 10 defaultCertificate
def half0450Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0451 : Certificate := decoded.getD 11 defaultCertificate
def half0451Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0452 : Certificate := decoded.getD 12 defaultCertificate
def half0452Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0453 : Certificate := decoded.getD 13 defaultCertificate
def half0453Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0454 : Certificate := decoded.getD 14 defaultCertificate
def half0454Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0455 : Certificate := decoded.getD 15 defaultCertificate
def half0455Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block026.half0440, GramData.Block026.half0440Geometry, half0440, half0440Plan⟩,
  ⟨GramData.Block026.half0441, GramData.Block026.half0441Geometry, half0441, half0441Plan⟩,
  ⟨GramData.Block026.half0442, GramData.Block026.half0442Geometry, half0442, half0442Plan⟩,
  ⟨GramData.Block026.half0443, GramData.Block026.half0443Geometry, half0443, half0443Plan⟩,
  ⟨GramData.Block026.half0444, GramData.Block026.half0444Geometry, half0444, half0444Plan⟩,
  ⟨GramData.Block026.half0445, GramData.Block026.half0445Geometry, half0445, half0445Plan⟩,
  ⟨GramData.Block026.half0446, GramData.Block026.half0446Geometry, half0446, half0446Plan⟩,
  ⟨GramData.Block026.half0447, GramData.Block026.half0447Geometry, half0447, half0447Plan⟩,
  ⟨GramData.Block026.half0448, GramData.Block026.half0448Geometry, half0448, half0448Plan⟩,
  ⟨GramData.Block026.half0449, GramData.Block026.half0449Geometry, half0449, half0449Plan⟩,
  ⟨GramData.Block026.half0450, GramData.Block026.half0450Geometry, half0450, half0450Plan⟩,
  ⟨GramData.Block026.half0451, GramData.Block026.half0451Geometry, half0451, half0451Plan⟩,
  ⟨GramData.Block026.half0452, GramData.Block026.half0452Geometry, half0452, half0452Plan⟩,
  ⟨GramData.Block026.half0453, GramData.Block026.half0453Geometry, half0453, half0453Plan⟩,
  ⟨GramData.Block026.half0454, GramData.Block026.half0454Geometry, half0454, half0454Plan⟩,
  ⟨GramData.Block026.half0455, GramData.Block026.half0455Geometry, half0455, half0455Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0440_checked : Entry.check
    ⟨GramData.Block026.half0440, GramData.Block026.half0440Geometry, half0440, half0440Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0440_check : check GramData.Block026.half0440 GramData.Block026.half0440Geometry half0440 = true :=
  (Bool.and_eq_true_iff.mp half0440_checked).1
theorem half0440_plan_check : HalfRowSemantics.check GramData.Block026.half0440.rows
    GramData.Block026.half0440Geometry HalfCapacityData.lines half0440Plan = true :=
  (Bool.and_eq_true_iff.mp half0440_checked).2

private theorem half0441_checked : Entry.check
    ⟨GramData.Block026.half0441, GramData.Block026.half0441Geometry, half0441, half0441Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0441_check : check GramData.Block026.half0441 GramData.Block026.half0441Geometry half0441 = true :=
  (Bool.and_eq_true_iff.mp half0441_checked).1
theorem half0441_plan_check : HalfRowSemantics.check GramData.Block026.half0441.rows
    GramData.Block026.half0441Geometry HalfCapacityData.lines half0441Plan = true :=
  (Bool.and_eq_true_iff.mp half0441_checked).2

private theorem half0442_checked : Entry.check
    ⟨GramData.Block026.half0442, GramData.Block026.half0442Geometry, half0442, half0442Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0442_check : check GramData.Block026.half0442 GramData.Block026.half0442Geometry half0442 = true :=
  (Bool.and_eq_true_iff.mp half0442_checked).1
theorem half0442_plan_check : HalfRowSemantics.check GramData.Block026.half0442.rows
    GramData.Block026.half0442Geometry HalfCapacityData.lines half0442Plan = true :=
  (Bool.and_eq_true_iff.mp half0442_checked).2

private theorem half0443_checked : Entry.check
    ⟨GramData.Block026.half0443, GramData.Block026.half0443Geometry, half0443, half0443Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0443_check : check GramData.Block026.half0443 GramData.Block026.half0443Geometry half0443 = true :=
  (Bool.and_eq_true_iff.mp half0443_checked).1
theorem half0443_plan_check : HalfRowSemantics.check GramData.Block026.half0443.rows
    GramData.Block026.half0443Geometry HalfCapacityData.lines half0443Plan = true :=
  (Bool.and_eq_true_iff.mp half0443_checked).2

private theorem half0444_checked : Entry.check
    ⟨GramData.Block026.half0444, GramData.Block026.half0444Geometry, half0444, half0444Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0444_check : check GramData.Block026.half0444 GramData.Block026.half0444Geometry half0444 = true :=
  (Bool.and_eq_true_iff.mp half0444_checked).1
theorem half0444_plan_check : HalfRowSemantics.check GramData.Block026.half0444.rows
    GramData.Block026.half0444Geometry HalfCapacityData.lines half0444Plan = true :=
  (Bool.and_eq_true_iff.mp half0444_checked).2

private theorem half0445_checked : Entry.check
    ⟨GramData.Block026.half0445, GramData.Block026.half0445Geometry, half0445, half0445Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0445_check : check GramData.Block026.half0445 GramData.Block026.half0445Geometry half0445 = true :=
  (Bool.and_eq_true_iff.mp half0445_checked).1
theorem half0445_plan_check : HalfRowSemantics.check GramData.Block026.half0445.rows
    GramData.Block026.half0445Geometry HalfCapacityData.lines half0445Plan = true :=
  (Bool.and_eq_true_iff.mp half0445_checked).2

private theorem half0446_checked : Entry.check
    ⟨GramData.Block026.half0446, GramData.Block026.half0446Geometry, half0446, half0446Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0446_check : check GramData.Block026.half0446 GramData.Block026.half0446Geometry half0446 = true :=
  (Bool.and_eq_true_iff.mp half0446_checked).1
theorem half0446_plan_check : HalfRowSemantics.check GramData.Block026.half0446.rows
    GramData.Block026.half0446Geometry HalfCapacityData.lines half0446Plan = true :=
  (Bool.and_eq_true_iff.mp half0446_checked).2

private theorem half0447_checked : Entry.check
    ⟨GramData.Block026.half0447, GramData.Block026.half0447Geometry, half0447, half0447Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0447_check : check GramData.Block026.half0447 GramData.Block026.half0447Geometry half0447 = true :=
  (Bool.and_eq_true_iff.mp half0447_checked).1
theorem half0447_plan_check : HalfRowSemantics.check GramData.Block026.half0447.rows
    GramData.Block026.half0447Geometry HalfCapacityData.lines half0447Plan = true :=
  (Bool.and_eq_true_iff.mp half0447_checked).2

private theorem half0448_checked : Entry.check
    ⟨GramData.Block026.half0448, GramData.Block026.half0448Geometry, half0448, half0448Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0448_check : check GramData.Block026.half0448 GramData.Block026.half0448Geometry half0448 = true :=
  (Bool.and_eq_true_iff.mp half0448_checked).1
theorem half0448_plan_check : HalfRowSemantics.check GramData.Block026.half0448.rows
    GramData.Block026.half0448Geometry HalfCapacityData.lines half0448Plan = true :=
  (Bool.and_eq_true_iff.mp half0448_checked).2

private theorem half0449_checked : Entry.check
    ⟨GramData.Block026.half0449, GramData.Block026.half0449Geometry, half0449, half0449Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0449_check : check GramData.Block026.half0449 GramData.Block026.half0449Geometry half0449 = true :=
  (Bool.and_eq_true_iff.mp half0449_checked).1
theorem half0449_plan_check : HalfRowSemantics.check GramData.Block026.half0449.rows
    GramData.Block026.half0449Geometry HalfCapacityData.lines half0449Plan = true :=
  (Bool.and_eq_true_iff.mp half0449_checked).2

private theorem half0450_checked : Entry.check
    ⟨GramData.Block026.half0450, GramData.Block026.half0450Geometry, half0450, half0450Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0450_check : check GramData.Block026.half0450 GramData.Block026.half0450Geometry half0450 = true :=
  (Bool.and_eq_true_iff.mp half0450_checked).1
theorem half0450_plan_check : HalfRowSemantics.check GramData.Block026.half0450.rows
    GramData.Block026.half0450Geometry HalfCapacityData.lines half0450Plan = true :=
  (Bool.and_eq_true_iff.mp half0450_checked).2

private theorem half0451_checked : Entry.check
    ⟨GramData.Block026.half0451, GramData.Block026.half0451Geometry, half0451, half0451Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0451_check : check GramData.Block026.half0451 GramData.Block026.half0451Geometry half0451 = true :=
  (Bool.and_eq_true_iff.mp half0451_checked).1
theorem half0451_plan_check : HalfRowSemantics.check GramData.Block026.half0451.rows
    GramData.Block026.half0451Geometry HalfCapacityData.lines half0451Plan = true :=
  (Bool.and_eq_true_iff.mp half0451_checked).2

private theorem half0452_checked : Entry.check
    ⟨GramData.Block026.half0452, GramData.Block026.half0452Geometry, half0452, half0452Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0452_check : check GramData.Block026.half0452 GramData.Block026.half0452Geometry half0452 = true :=
  (Bool.and_eq_true_iff.mp half0452_checked).1
theorem half0452_plan_check : HalfRowSemantics.check GramData.Block026.half0452.rows
    GramData.Block026.half0452Geometry HalfCapacityData.lines half0452Plan = true :=
  (Bool.and_eq_true_iff.mp half0452_checked).2

private theorem half0453_checked : Entry.check
    ⟨GramData.Block026.half0453, GramData.Block026.half0453Geometry, half0453, half0453Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0453_check : check GramData.Block026.half0453 GramData.Block026.half0453Geometry half0453 = true :=
  (Bool.and_eq_true_iff.mp half0453_checked).1
theorem half0453_plan_check : HalfRowSemantics.check GramData.Block026.half0453.rows
    GramData.Block026.half0453Geometry HalfCapacityData.lines half0453Plan = true :=
  (Bool.and_eq_true_iff.mp half0453_checked).2

private theorem half0454_checked : Entry.check
    ⟨GramData.Block026.half0454, GramData.Block026.half0454Geometry, half0454, half0454Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0454_check : check GramData.Block026.half0454 GramData.Block026.half0454Geometry half0454 = true :=
  (Bool.and_eq_true_iff.mp half0454_checked).1
theorem half0454_plan_check : HalfRowSemantics.check GramData.Block026.half0454.rows
    GramData.Block026.half0454Geometry HalfCapacityData.lines half0454Plan = true :=
  (Bool.and_eq_true_iff.mp half0454_checked).2

private theorem half0455_checked : Entry.check
    ⟨GramData.Block026.half0455, GramData.Block026.half0455Geometry, half0455, half0455Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0455_check : check GramData.Block026.half0455 GramData.Block026.half0455Geometry half0455 = true :=
  (Bool.and_eq_true_iff.mp half0455_checked).1
theorem half0455_plan_check : HalfRowSemantics.check GramData.Block026.half0455.rows
    GramData.Block026.half0455Geometry HalfCapacityData.lines half0455Plan = true :=
  (Bool.and_eq_true_iff.mp half0455_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block026
