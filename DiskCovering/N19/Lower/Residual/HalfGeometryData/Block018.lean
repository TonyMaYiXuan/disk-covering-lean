module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block018
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block018
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block018
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9vvJ8Mm8TGG5[ZKm@I,TvQumI@z1N$Xl%1DD2A5p02yBr7uRtZyNzMJ?tb2x0NYve45(ptTnbshd!#ES91CqN-Q.pY@3.KzS4aR^RR4gB1wh.D0=%hxe*7^q0IK4cnQff1aD,)BKvbhOF?D3(8_0+,H&U(?19+/[:tOBp3^Py[0BM;U41xsWYT*okxPYlf;1&11Wl/1;sFq)J1ysPSxd.?_yVO&hs@B6SDkcOP9Rdj8UFI/aT!u0g1w;:B5&-E3fdqgR,_:]8G;1&:qCg.50D@.b4nPWt8as@*1[u+N"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0312 : Certificate := decoded.getD 0 defaultCertificate
def half0312Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0313 : Certificate := decoded.getD 1 defaultCertificate
def half0313Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0314 : Certificate := decoded.getD 2 defaultCertificate
def half0314Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0315 : Certificate := decoded.getD 3 defaultCertificate
def half0315Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0316 : Certificate := decoded.getD 4 defaultCertificate
def half0316Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0317 : Certificate := decoded.getD 5 defaultCertificate
def half0317Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0318 : Certificate := decoded.getD 6 defaultCertificate
def half0318Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0319 : Certificate := decoded.getD 7 defaultCertificate
def half0319Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0320 : Certificate := decoded.getD 8 defaultCertificate
def half0320Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0321 : Certificate := decoded.getD 9 defaultCertificate
def half0321Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0322 : Certificate := decoded.getD 10 defaultCertificate
def half0322Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0323 : Certificate := decoded.getD 11 defaultCertificate
def half0323Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0324 : Certificate := decoded.getD 12 defaultCertificate
def half0324Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0325 : Certificate := decoded.getD 13 defaultCertificate
def half0325Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0326 : Certificate := decoded.getD 14 defaultCertificate
def half0326Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0327 : Certificate := decoded.getD 15 defaultCertificate
def half0327Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block018.half0312, GramData.Hexagon.Block018.half0312Geometry, half0312, half0312Plan⟩,
  ⟨GramData.Hexagon.Block018.half0313, GramData.Hexagon.Block018.half0313Geometry, half0313, half0313Plan⟩,
  ⟨GramData.Hexagon.Block018.half0314, GramData.Hexagon.Block018.half0314Geometry, half0314, half0314Plan⟩,
  ⟨GramData.Hexagon.Block018.half0315, GramData.Hexagon.Block018.half0315Geometry, half0315, half0315Plan⟩,
  ⟨GramData.Hexagon.Block018.half0316, GramData.Hexagon.Block018.half0316Geometry, half0316, half0316Plan⟩,
  ⟨GramData.Hexagon.Block018.half0317, GramData.Hexagon.Block018.half0317Geometry, half0317, half0317Plan⟩,
  ⟨GramData.Hexagon.Block018.half0318, GramData.Hexagon.Block018.half0318Geometry, half0318, half0318Plan⟩,
  ⟨GramData.Hexagon.Block018.half0319, GramData.Hexagon.Block018.half0319Geometry, half0319, half0319Plan⟩,
  ⟨GramData.Hexagon.Block018.half0320, GramData.Hexagon.Block018.half0320Geometry, half0320, half0320Plan⟩,
  ⟨GramData.Hexagon.Block018.half0321, GramData.Hexagon.Block018.half0321Geometry, half0321, half0321Plan⟩,
  ⟨GramData.Hexagon.Block018.half0322, GramData.Hexagon.Block018.half0322Geometry, half0322, half0322Plan⟩,
  ⟨GramData.Hexagon.Block018.half0323, GramData.Hexagon.Block018.half0323Geometry, half0323, half0323Plan⟩,
  ⟨GramData.Hexagon.Block018.half0324, GramData.Hexagon.Block018.half0324Geometry, half0324, half0324Plan⟩,
  ⟨GramData.Hexagon.Block018.half0325, GramData.Hexagon.Block018.half0325Geometry, half0325, half0325Plan⟩,
  ⟨GramData.Hexagon.Block018.half0326, GramData.Hexagon.Block018.half0326Geometry, half0326, half0326Plan⟩,
  ⟨GramData.Hexagon.Block018.half0327, GramData.Hexagon.Block018.half0327Geometry, half0327, half0327Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0312_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0312, GramData.Hexagon.Block018.half0312Geometry, half0312, half0312Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0312_check : check GramData.Hexagon.Block018.half0312 GramData.Hexagon.Block018.half0312Geometry half0312 = true :=
  (Bool.and_eq_true_iff.mp half0312_checked).1
theorem half0312_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0312.rows
    GramData.Hexagon.Block018.half0312Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0312Plan = true :=
  (Bool.and_eq_true_iff.mp half0312_checked).2

private theorem half0313_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0313, GramData.Hexagon.Block018.half0313Geometry, half0313, half0313Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0313_check : check GramData.Hexagon.Block018.half0313 GramData.Hexagon.Block018.half0313Geometry half0313 = true :=
  (Bool.and_eq_true_iff.mp half0313_checked).1
theorem half0313_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0313.rows
    GramData.Hexagon.Block018.half0313Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0313Plan = true :=
  (Bool.and_eq_true_iff.mp half0313_checked).2

private theorem half0314_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0314, GramData.Hexagon.Block018.half0314Geometry, half0314, half0314Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0314_check : check GramData.Hexagon.Block018.half0314 GramData.Hexagon.Block018.half0314Geometry half0314 = true :=
  (Bool.and_eq_true_iff.mp half0314_checked).1
theorem half0314_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0314.rows
    GramData.Hexagon.Block018.half0314Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0314Plan = true :=
  (Bool.and_eq_true_iff.mp half0314_checked).2

private theorem half0315_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0315, GramData.Hexagon.Block018.half0315Geometry, half0315, half0315Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0315_check : check GramData.Hexagon.Block018.half0315 GramData.Hexagon.Block018.half0315Geometry half0315 = true :=
  (Bool.and_eq_true_iff.mp half0315_checked).1
theorem half0315_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0315.rows
    GramData.Hexagon.Block018.half0315Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0315Plan = true :=
  (Bool.and_eq_true_iff.mp half0315_checked).2

private theorem half0316_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0316, GramData.Hexagon.Block018.half0316Geometry, half0316, half0316Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0316_check : check GramData.Hexagon.Block018.half0316 GramData.Hexagon.Block018.half0316Geometry half0316 = true :=
  (Bool.and_eq_true_iff.mp half0316_checked).1
theorem half0316_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0316.rows
    GramData.Hexagon.Block018.half0316Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0316Plan = true :=
  (Bool.and_eq_true_iff.mp half0316_checked).2

private theorem half0317_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0317, GramData.Hexagon.Block018.half0317Geometry, half0317, half0317Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0317_check : check GramData.Hexagon.Block018.half0317 GramData.Hexagon.Block018.half0317Geometry half0317 = true :=
  (Bool.and_eq_true_iff.mp half0317_checked).1
theorem half0317_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0317.rows
    GramData.Hexagon.Block018.half0317Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0317Plan = true :=
  (Bool.and_eq_true_iff.mp half0317_checked).2

private theorem half0318_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0318, GramData.Hexagon.Block018.half0318Geometry, half0318, half0318Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0318_check : check GramData.Hexagon.Block018.half0318 GramData.Hexagon.Block018.half0318Geometry half0318 = true :=
  (Bool.and_eq_true_iff.mp half0318_checked).1
theorem half0318_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0318.rows
    GramData.Hexagon.Block018.half0318Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0318Plan = true :=
  (Bool.and_eq_true_iff.mp half0318_checked).2

private theorem half0319_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0319, GramData.Hexagon.Block018.half0319Geometry, half0319, half0319Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0319_check : check GramData.Hexagon.Block018.half0319 GramData.Hexagon.Block018.half0319Geometry half0319 = true :=
  (Bool.and_eq_true_iff.mp half0319_checked).1
theorem half0319_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0319.rows
    GramData.Hexagon.Block018.half0319Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0319Plan = true :=
  (Bool.and_eq_true_iff.mp half0319_checked).2

private theorem half0320_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0320, GramData.Hexagon.Block018.half0320Geometry, half0320, half0320Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0320_check : check GramData.Hexagon.Block018.half0320 GramData.Hexagon.Block018.half0320Geometry half0320 = true :=
  (Bool.and_eq_true_iff.mp half0320_checked).1
theorem half0320_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0320.rows
    GramData.Hexagon.Block018.half0320Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0320Plan = true :=
  (Bool.and_eq_true_iff.mp half0320_checked).2

private theorem half0321_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0321, GramData.Hexagon.Block018.half0321Geometry, half0321, half0321Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0321_check : check GramData.Hexagon.Block018.half0321 GramData.Hexagon.Block018.half0321Geometry half0321 = true :=
  (Bool.and_eq_true_iff.mp half0321_checked).1
theorem half0321_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0321.rows
    GramData.Hexagon.Block018.half0321Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0321Plan = true :=
  (Bool.and_eq_true_iff.mp half0321_checked).2

private theorem half0322_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0322, GramData.Hexagon.Block018.half0322Geometry, half0322, half0322Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0322_check : check GramData.Hexagon.Block018.half0322 GramData.Hexagon.Block018.half0322Geometry half0322 = true :=
  (Bool.and_eq_true_iff.mp half0322_checked).1
theorem half0322_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0322.rows
    GramData.Hexagon.Block018.half0322Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0322Plan = true :=
  (Bool.and_eq_true_iff.mp half0322_checked).2

private theorem half0323_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0323, GramData.Hexagon.Block018.half0323Geometry, half0323, half0323Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0323_check : check GramData.Hexagon.Block018.half0323 GramData.Hexagon.Block018.half0323Geometry half0323 = true :=
  (Bool.and_eq_true_iff.mp half0323_checked).1
theorem half0323_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0323.rows
    GramData.Hexagon.Block018.half0323Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0323Plan = true :=
  (Bool.and_eq_true_iff.mp half0323_checked).2

private theorem half0324_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0324, GramData.Hexagon.Block018.half0324Geometry, half0324, half0324Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0324_check : check GramData.Hexagon.Block018.half0324 GramData.Hexagon.Block018.half0324Geometry half0324 = true :=
  (Bool.and_eq_true_iff.mp half0324_checked).1
theorem half0324_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0324.rows
    GramData.Hexagon.Block018.half0324Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0324Plan = true :=
  (Bool.and_eq_true_iff.mp half0324_checked).2

private theorem half0325_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0325, GramData.Hexagon.Block018.half0325Geometry, half0325, half0325Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0325_check : check GramData.Hexagon.Block018.half0325 GramData.Hexagon.Block018.half0325Geometry half0325 = true :=
  (Bool.and_eq_true_iff.mp half0325_checked).1
theorem half0325_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0325.rows
    GramData.Hexagon.Block018.half0325Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0325Plan = true :=
  (Bool.and_eq_true_iff.mp half0325_checked).2

private theorem half0326_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0326, GramData.Hexagon.Block018.half0326Geometry, half0326, half0326Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0326_check : check GramData.Hexagon.Block018.half0326 GramData.Hexagon.Block018.half0326Geometry half0326 = true :=
  (Bool.and_eq_true_iff.mp half0326_checked).1
theorem half0326_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0326.rows
    GramData.Hexagon.Block018.half0326Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0326Plan = true :=
  (Bool.and_eq_true_iff.mp half0326_checked).2

private theorem half0327_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block018.half0327, GramData.Hexagon.Block018.half0327Geometry, half0327, half0327Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0327_check : check GramData.Hexagon.Block018.half0327 GramData.Hexagon.Block018.half0327Geometry half0327 = true :=
  (Bool.and_eq_true_iff.mp half0327_checked).1
theorem half0327_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block018.half0327.rows
    GramData.Hexagon.Block018.half0327Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0327Plan = true :=
  (Bool.and_eq_true_iff.mp half0327_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block018
