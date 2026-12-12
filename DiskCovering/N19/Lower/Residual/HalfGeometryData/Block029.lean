module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block029
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block029
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block029
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(1@A/%9UL1Pb#oscG5^C*Fh4*Bbr_aGD:g#uoo2HuAX_Fw1%4DF.[.6uutpoxyA54,ghv61ytjlT5tZuy%WFL@uXKfE2LjsVEI:rdNKlA=AvAyl0-QFkY?#RiM**jb^Ab5.mwYzvx60mu3c~;YtN-_#Km_ERXKDly-yW5GL0YZTKm^mA6%qjjv?H6QD22-*f+/4TK8fMEIKzI8DC&TWsO0oxg_pxl45dr_oo]x?08S@;h_Zzg3YGC9fT$aYw)#rg*gghaKowmMk*E+xFygv%1#m4E02LAeR7eCBY6KDhXt0,gSWGfD1w;:B5&-E34j$"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0488 : Certificate := decoded.getD 0 defaultCertificate
def half0488Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0489 : Certificate := decoded.getD 1 defaultCertificate
def half0489Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0490 : Certificate := decoded.getD 2 defaultCertificate
def half0490Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0491 : Certificate := decoded.getD 3 defaultCertificate
def half0491Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0492 : Certificate := decoded.getD 4 defaultCertificate
def half0492Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0493 : Certificate := decoded.getD 5 defaultCertificate
def half0493Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0494 : Certificate := decoded.getD 6 defaultCertificate
def half0494Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0495 : Certificate := decoded.getD 7 defaultCertificate
def half0495Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0496 : Certificate := decoded.getD 8 defaultCertificate
def half0496Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0497 : Certificate := decoded.getD 9 defaultCertificate
def half0497Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0498 : Certificate := decoded.getD 10 defaultCertificate
def half0498Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0499 : Certificate := decoded.getD 11 defaultCertificate
def half0499Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0500 : Certificate := decoded.getD 12 defaultCertificate
def half0500Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0501 : Certificate := decoded.getD 13 defaultCertificate
def half0501Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0502 : Certificate := decoded.getD 14 defaultCertificate
def half0502Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0503 : Certificate := decoded.getD 15 defaultCertificate
def half0503Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block029.half0488, GramData.Hexagon.Block029.half0488Geometry, half0488, half0488Plan⟩,
  ⟨GramData.Hexagon.Block029.half0489, GramData.Hexagon.Block029.half0489Geometry, half0489, half0489Plan⟩,
  ⟨GramData.Hexagon.Block029.half0490, GramData.Hexagon.Block029.half0490Geometry, half0490, half0490Plan⟩,
  ⟨GramData.Hexagon.Block029.half0491, GramData.Hexagon.Block029.half0491Geometry, half0491, half0491Plan⟩,
  ⟨GramData.Hexagon.Block029.half0492, GramData.Hexagon.Block029.half0492Geometry, half0492, half0492Plan⟩,
  ⟨GramData.Hexagon.Block029.half0493, GramData.Hexagon.Block029.half0493Geometry, half0493, half0493Plan⟩,
  ⟨GramData.Hexagon.Block029.half0494, GramData.Hexagon.Block029.half0494Geometry, half0494, half0494Plan⟩,
  ⟨GramData.Hexagon.Block029.half0495, GramData.Hexagon.Block029.half0495Geometry, half0495, half0495Plan⟩,
  ⟨GramData.Hexagon.Block029.half0496, GramData.Hexagon.Block029.half0496Geometry, half0496, half0496Plan⟩,
  ⟨GramData.Hexagon.Block029.half0497, GramData.Hexagon.Block029.half0497Geometry, half0497, half0497Plan⟩,
  ⟨GramData.Hexagon.Block029.half0498, GramData.Hexagon.Block029.half0498Geometry, half0498, half0498Plan⟩,
  ⟨GramData.Hexagon.Block029.half0499, GramData.Hexagon.Block029.half0499Geometry, half0499, half0499Plan⟩,
  ⟨GramData.Hexagon.Block029.half0500, GramData.Hexagon.Block029.half0500Geometry, half0500, half0500Plan⟩,
  ⟨GramData.Hexagon.Block029.half0501, GramData.Hexagon.Block029.half0501Geometry, half0501, half0501Plan⟩,
  ⟨GramData.Hexagon.Block029.half0502, GramData.Hexagon.Block029.half0502Geometry, half0502, half0502Plan⟩,
  ⟨GramData.Hexagon.Block029.half0503, GramData.Hexagon.Block029.half0503Geometry, half0503, half0503Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0488_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0488, GramData.Hexagon.Block029.half0488Geometry, half0488, half0488Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0488_check : check GramData.Hexagon.Block029.half0488 GramData.Hexagon.Block029.half0488Geometry half0488 = true :=
  (Bool.and_eq_true_iff.mp half0488_checked).1
theorem half0488_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0488.rows
    GramData.Hexagon.Block029.half0488Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0488Plan = true :=
  (Bool.and_eq_true_iff.mp half0488_checked).2

private theorem half0489_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0489, GramData.Hexagon.Block029.half0489Geometry, half0489, half0489Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0489_check : check GramData.Hexagon.Block029.half0489 GramData.Hexagon.Block029.half0489Geometry half0489 = true :=
  (Bool.and_eq_true_iff.mp half0489_checked).1
theorem half0489_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0489.rows
    GramData.Hexagon.Block029.half0489Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0489Plan = true :=
  (Bool.and_eq_true_iff.mp half0489_checked).2

private theorem half0490_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0490, GramData.Hexagon.Block029.half0490Geometry, half0490, half0490Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0490_check : check GramData.Hexagon.Block029.half0490 GramData.Hexagon.Block029.half0490Geometry half0490 = true :=
  (Bool.and_eq_true_iff.mp half0490_checked).1
theorem half0490_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0490.rows
    GramData.Hexagon.Block029.half0490Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0490Plan = true :=
  (Bool.and_eq_true_iff.mp half0490_checked).2

private theorem half0491_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0491, GramData.Hexagon.Block029.half0491Geometry, half0491, half0491Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0491_check : check GramData.Hexagon.Block029.half0491 GramData.Hexagon.Block029.half0491Geometry half0491 = true :=
  (Bool.and_eq_true_iff.mp half0491_checked).1
theorem half0491_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0491.rows
    GramData.Hexagon.Block029.half0491Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0491Plan = true :=
  (Bool.and_eq_true_iff.mp half0491_checked).2

private theorem half0492_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0492, GramData.Hexagon.Block029.half0492Geometry, half0492, half0492Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0492_check : check GramData.Hexagon.Block029.half0492 GramData.Hexagon.Block029.half0492Geometry half0492 = true :=
  (Bool.and_eq_true_iff.mp half0492_checked).1
theorem half0492_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0492.rows
    GramData.Hexagon.Block029.half0492Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0492Plan = true :=
  (Bool.and_eq_true_iff.mp half0492_checked).2

private theorem half0493_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0493, GramData.Hexagon.Block029.half0493Geometry, half0493, half0493Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0493_check : check GramData.Hexagon.Block029.half0493 GramData.Hexagon.Block029.half0493Geometry half0493 = true :=
  (Bool.and_eq_true_iff.mp half0493_checked).1
theorem half0493_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0493.rows
    GramData.Hexagon.Block029.half0493Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0493Plan = true :=
  (Bool.and_eq_true_iff.mp half0493_checked).2

private theorem half0494_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0494, GramData.Hexagon.Block029.half0494Geometry, half0494, half0494Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0494_check : check GramData.Hexagon.Block029.half0494 GramData.Hexagon.Block029.half0494Geometry half0494 = true :=
  (Bool.and_eq_true_iff.mp half0494_checked).1
theorem half0494_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0494.rows
    GramData.Hexagon.Block029.half0494Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0494Plan = true :=
  (Bool.and_eq_true_iff.mp half0494_checked).2

private theorem half0495_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0495, GramData.Hexagon.Block029.half0495Geometry, half0495, half0495Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0495_check : check GramData.Hexagon.Block029.half0495 GramData.Hexagon.Block029.half0495Geometry half0495 = true :=
  (Bool.and_eq_true_iff.mp half0495_checked).1
theorem half0495_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0495.rows
    GramData.Hexagon.Block029.half0495Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0495Plan = true :=
  (Bool.and_eq_true_iff.mp half0495_checked).2

private theorem half0496_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0496, GramData.Hexagon.Block029.half0496Geometry, half0496, half0496Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0496_check : check GramData.Hexagon.Block029.half0496 GramData.Hexagon.Block029.half0496Geometry half0496 = true :=
  (Bool.and_eq_true_iff.mp half0496_checked).1
theorem half0496_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0496.rows
    GramData.Hexagon.Block029.half0496Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0496Plan = true :=
  (Bool.and_eq_true_iff.mp half0496_checked).2

private theorem half0497_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0497, GramData.Hexagon.Block029.half0497Geometry, half0497, half0497Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0497_check : check GramData.Hexagon.Block029.half0497 GramData.Hexagon.Block029.half0497Geometry half0497 = true :=
  (Bool.and_eq_true_iff.mp half0497_checked).1
theorem half0497_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0497.rows
    GramData.Hexagon.Block029.half0497Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0497Plan = true :=
  (Bool.and_eq_true_iff.mp half0497_checked).2

private theorem half0498_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0498, GramData.Hexagon.Block029.half0498Geometry, half0498, half0498Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0498_check : check GramData.Hexagon.Block029.half0498 GramData.Hexagon.Block029.half0498Geometry half0498 = true :=
  (Bool.and_eq_true_iff.mp half0498_checked).1
theorem half0498_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0498.rows
    GramData.Hexagon.Block029.half0498Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0498Plan = true :=
  (Bool.and_eq_true_iff.mp half0498_checked).2

private theorem half0499_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0499, GramData.Hexagon.Block029.half0499Geometry, half0499, half0499Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0499_check : check GramData.Hexagon.Block029.half0499 GramData.Hexagon.Block029.half0499Geometry half0499 = true :=
  (Bool.and_eq_true_iff.mp half0499_checked).1
theorem half0499_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0499.rows
    GramData.Hexagon.Block029.half0499Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0499Plan = true :=
  (Bool.and_eq_true_iff.mp half0499_checked).2

private theorem half0500_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0500, GramData.Hexagon.Block029.half0500Geometry, half0500, half0500Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0500_check : check GramData.Hexagon.Block029.half0500 GramData.Hexagon.Block029.half0500Geometry half0500 = true :=
  (Bool.and_eq_true_iff.mp half0500_checked).1
theorem half0500_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0500.rows
    GramData.Hexagon.Block029.half0500Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0500Plan = true :=
  (Bool.and_eq_true_iff.mp half0500_checked).2

private theorem half0501_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0501, GramData.Hexagon.Block029.half0501Geometry, half0501, half0501Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0501_check : check GramData.Hexagon.Block029.half0501 GramData.Hexagon.Block029.half0501Geometry half0501 = true :=
  (Bool.and_eq_true_iff.mp half0501_checked).1
theorem half0501_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0501.rows
    GramData.Hexagon.Block029.half0501Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0501Plan = true :=
  (Bool.and_eq_true_iff.mp half0501_checked).2

private theorem half0502_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0502, GramData.Hexagon.Block029.half0502Geometry, half0502, half0502Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0502_check : check GramData.Hexagon.Block029.half0502 GramData.Hexagon.Block029.half0502Geometry half0502 = true :=
  (Bool.and_eq_true_iff.mp half0502_checked).1
theorem half0502_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0502.rows
    GramData.Hexagon.Block029.half0502Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0502Plan = true :=
  (Bool.and_eq_true_iff.mp half0502_checked).2

private theorem half0503_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block029.half0503, GramData.Hexagon.Block029.half0503Geometry, half0503, half0503Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0503_check : check GramData.Hexagon.Block029.half0503 GramData.Hexagon.Block029.half0503Geometry half0503 = true :=
  (Bool.and_eq_true_iff.mp half0503_checked).1
theorem half0503_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block029.half0503.rows
    GramData.Hexagon.Block029.half0503Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0503Plan = true :=
  (Bool.and_eq_true_iff.mp half0503_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block029
