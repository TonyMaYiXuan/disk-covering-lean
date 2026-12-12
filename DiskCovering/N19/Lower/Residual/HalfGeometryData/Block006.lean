module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block006
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block006
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block006
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15W-GukLI5*Gm:)0&vQumI@z1N$Xl%1DD2A5p02yBrFRtRayNqGldKu?Y0Bx,K22;P+E(I*$z0wtv4h6QBaDa)H[uLGVtE2!fDu2L50Z/+1fVMG@AHNKt09AOV%(l*1xI!^mASzLsHN+8K4(.cw8:v;V0NyCiy4X8=!xl2~fEs3,10aDonz%zCIv?=h,H[!MjH)G.l=iPD0ach44nhoATwQFGYSh4k6%zsty5q=k!y8Lc0R,53pDI,S*Ku&]Ph9kP,ydSWBQDakXE$vB01S//*m_bspmab~&:(?W3@t,=(gaX~gd~UIAq$6W/x3Z4gCk~yhygDkK,vHkK.EIdMb..Gv=)0Z+FRN(Km_Hy4mk)hL7FSE0m"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0105 : Certificate := decoded.getD 0 defaultCertificate
def half0105Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0106 : Certificate := decoded.getD 1 defaultCertificate
def half0106Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0107 : Certificate := decoded.getD 2 defaultCertificate
def half0107Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0108 : Certificate := decoded.getD 3 defaultCertificate
def half0108Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0109 : Certificate := decoded.getD 4 defaultCertificate
def half0109Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0110 : Certificate := decoded.getD 5 defaultCertificate
def half0110Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0114 : Certificate := decoded.getD 6 defaultCertificate
def half0114Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0115 : Certificate := decoded.getD 7 defaultCertificate
def half0115Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0116 : Certificate := decoded.getD 8 defaultCertificate
def half0116Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0117 : Certificate := decoded.getD 9 defaultCertificate
def half0117Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0118 : Certificate := decoded.getD 10 defaultCertificate
def half0118Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0119 : Certificate := decoded.getD 11 defaultCertificate
def half0119Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0120 : Certificate := decoded.getD 12 defaultCertificate
def half0120Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0121 : Certificate := decoded.getD 13 defaultCertificate
def half0121Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0122 : Certificate := decoded.getD 14 defaultCertificate
def half0122Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0123 : Certificate := decoded.getD 15 defaultCertificate
def half0123Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block006.half0105, GramData.Hexagon.Block006.half0105Geometry, half0105, half0105Plan⟩,
  ⟨GramData.Hexagon.Block006.half0106, GramData.Hexagon.Block006.half0106Geometry, half0106, half0106Plan⟩,
  ⟨GramData.Hexagon.Block006.half0107, GramData.Hexagon.Block006.half0107Geometry, half0107, half0107Plan⟩,
  ⟨GramData.Hexagon.Block006.half0108, GramData.Hexagon.Block006.half0108Geometry, half0108, half0108Plan⟩,
  ⟨GramData.Hexagon.Block006.half0109, GramData.Hexagon.Block006.half0109Geometry, half0109, half0109Plan⟩,
  ⟨GramData.Hexagon.Block006.half0110, GramData.Hexagon.Block006.half0110Geometry, half0110, half0110Plan⟩,
  ⟨GramData.Hexagon.Block006.half0114, GramData.Hexagon.Block006.half0114Geometry, half0114, half0114Plan⟩,
  ⟨GramData.Hexagon.Block006.half0115, GramData.Hexagon.Block006.half0115Geometry, half0115, half0115Plan⟩,
  ⟨GramData.Hexagon.Block006.half0116, GramData.Hexagon.Block006.half0116Geometry, half0116, half0116Plan⟩,
  ⟨GramData.Hexagon.Block006.half0117, GramData.Hexagon.Block006.half0117Geometry, half0117, half0117Plan⟩,
  ⟨GramData.Hexagon.Block006.half0118, GramData.Hexagon.Block006.half0118Geometry, half0118, half0118Plan⟩,
  ⟨GramData.Hexagon.Block006.half0119, GramData.Hexagon.Block006.half0119Geometry, half0119, half0119Plan⟩,
  ⟨GramData.Hexagon.Block006.half0120, GramData.Hexagon.Block006.half0120Geometry, half0120, half0120Plan⟩,
  ⟨GramData.Hexagon.Block006.half0121, GramData.Hexagon.Block006.half0121Geometry, half0121, half0121Plan⟩,
  ⟨GramData.Hexagon.Block006.half0122, GramData.Hexagon.Block006.half0122Geometry, half0122, half0122Plan⟩,
  ⟨GramData.Hexagon.Block006.half0123, GramData.Hexagon.Block006.half0123Geometry, half0123, half0123Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0105_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0105, GramData.Hexagon.Block006.half0105Geometry, half0105, half0105Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0105_check : check GramData.Hexagon.Block006.half0105 GramData.Hexagon.Block006.half0105Geometry half0105 = true :=
  (Bool.and_eq_true_iff.mp half0105_checked).1
theorem half0105_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0105.rows
    GramData.Hexagon.Block006.half0105Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0105Plan = true :=
  (Bool.and_eq_true_iff.mp half0105_checked).2

private theorem half0106_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0106, GramData.Hexagon.Block006.half0106Geometry, half0106, half0106Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0106_check : check GramData.Hexagon.Block006.half0106 GramData.Hexagon.Block006.half0106Geometry half0106 = true :=
  (Bool.and_eq_true_iff.mp half0106_checked).1
theorem half0106_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0106.rows
    GramData.Hexagon.Block006.half0106Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0106Plan = true :=
  (Bool.and_eq_true_iff.mp half0106_checked).2

private theorem half0107_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0107, GramData.Hexagon.Block006.half0107Geometry, half0107, half0107Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0107_check : check GramData.Hexagon.Block006.half0107 GramData.Hexagon.Block006.half0107Geometry half0107 = true :=
  (Bool.and_eq_true_iff.mp half0107_checked).1
theorem half0107_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0107.rows
    GramData.Hexagon.Block006.half0107Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0107Plan = true :=
  (Bool.and_eq_true_iff.mp half0107_checked).2

private theorem half0108_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0108, GramData.Hexagon.Block006.half0108Geometry, half0108, half0108Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0108_check : check GramData.Hexagon.Block006.half0108 GramData.Hexagon.Block006.half0108Geometry half0108 = true :=
  (Bool.and_eq_true_iff.mp half0108_checked).1
theorem half0108_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0108.rows
    GramData.Hexagon.Block006.half0108Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0108Plan = true :=
  (Bool.and_eq_true_iff.mp half0108_checked).2

private theorem half0109_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0109, GramData.Hexagon.Block006.half0109Geometry, half0109, half0109Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0109_check : check GramData.Hexagon.Block006.half0109 GramData.Hexagon.Block006.half0109Geometry half0109 = true :=
  (Bool.and_eq_true_iff.mp half0109_checked).1
theorem half0109_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0109.rows
    GramData.Hexagon.Block006.half0109Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0109Plan = true :=
  (Bool.and_eq_true_iff.mp half0109_checked).2

private theorem half0110_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0110, GramData.Hexagon.Block006.half0110Geometry, half0110, half0110Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0110_check : check GramData.Hexagon.Block006.half0110 GramData.Hexagon.Block006.half0110Geometry half0110 = true :=
  (Bool.and_eq_true_iff.mp half0110_checked).1
theorem half0110_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0110.rows
    GramData.Hexagon.Block006.half0110Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0110Plan = true :=
  (Bool.and_eq_true_iff.mp half0110_checked).2

private theorem half0114_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0114, GramData.Hexagon.Block006.half0114Geometry, half0114, half0114Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0114_check : check GramData.Hexagon.Block006.half0114 GramData.Hexagon.Block006.half0114Geometry half0114 = true :=
  (Bool.and_eq_true_iff.mp half0114_checked).1
theorem half0114_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0114.rows
    GramData.Hexagon.Block006.half0114Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0114Plan = true :=
  (Bool.and_eq_true_iff.mp half0114_checked).2

private theorem half0115_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0115, GramData.Hexagon.Block006.half0115Geometry, half0115, half0115Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0115_check : check GramData.Hexagon.Block006.half0115 GramData.Hexagon.Block006.half0115Geometry half0115 = true :=
  (Bool.and_eq_true_iff.mp half0115_checked).1
theorem half0115_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0115.rows
    GramData.Hexagon.Block006.half0115Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0115Plan = true :=
  (Bool.and_eq_true_iff.mp half0115_checked).2

private theorem half0116_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0116, GramData.Hexagon.Block006.half0116Geometry, half0116, half0116Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0116_check : check GramData.Hexagon.Block006.half0116 GramData.Hexagon.Block006.half0116Geometry half0116 = true :=
  (Bool.and_eq_true_iff.mp half0116_checked).1
theorem half0116_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0116.rows
    GramData.Hexagon.Block006.half0116Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0116Plan = true :=
  (Bool.and_eq_true_iff.mp half0116_checked).2

private theorem half0117_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0117, GramData.Hexagon.Block006.half0117Geometry, half0117, half0117Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0117_check : check GramData.Hexagon.Block006.half0117 GramData.Hexagon.Block006.half0117Geometry half0117 = true :=
  (Bool.and_eq_true_iff.mp half0117_checked).1
theorem half0117_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0117.rows
    GramData.Hexagon.Block006.half0117Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0117Plan = true :=
  (Bool.and_eq_true_iff.mp half0117_checked).2

private theorem half0118_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0118, GramData.Hexagon.Block006.half0118Geometry, half0118, half0118Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0118_check : check GramData.Hexagon.Block006.half0118 GramData.Hexagon.Block006.half0118Geometry half0118 = true :=
  (Bool.and_eq_true_iff.mp half0118_checked).1
theorem half0118_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0118.rows
    GramData.Hexagon.Block006.half0118Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0118Plan = true :=
  (Bool.and_eq_true_iff.mp half0118_checked).2

private theorem half0119_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0119, GramData.Hexagon.Block006.half0119Geometry, half0119, half0119Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0119_check : check GramData.Hexagon.Block006.half0119 GramData.Hexagon.Block006.half0119Geometry half0119 = true :=
  (Bool.and_eq_true_iff.mp half0119_checked).1
theorem half0119_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0119.rows
    GramData.Hexagon.Block006.half0119Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0119Plan = true :=
  (Bool.and_eq_true_iff.mp half0119_checked).2

private theorem half0120_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0120, GramData.Hexagon.Block006.half0120Geometry, half0120, half0120Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0120_check : check GramData.Hexagon.Block006.half0120 GramData.Hexagon.Block006.half0120Geometry half0120 = true :=
  (Bool.and_eq_true_iff.mp half0120_checked).1
theorem half0120_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0120.rows
    GramData.Hexagon.Block006.half0120Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0120Plan = true :=
  (Bool.and_eq_true_iff.mp half0120_checked).2

private theorem half0121_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0121, GramData.Hexagon.Block006.half0121Geometry, half0121, half0121Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0121_check : check GramData.Hexagon.Block006.half0121 GramData.Hexagon.Block006.half0121Geometry half0121 = true :=
  (Bool.and_eq_true_iff.mp half0121_checked).1
theorem half0121_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0121.rows
    GramData.Hexagon.Block006.half0121Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0121Plan = true :=
  (Bool.and_eq_true_iff.mp half0121_checked).2

private theorem half0122_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0122, GramData.Hexagon.Block006.half0122Geometry, half0122, half0122Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0122_check : check GramData.Hexagon.Block006.half0122 GramData.Hexagon.Block006.half0122Geometry half0122 = true :=
  (Bool.and_eq_true_iff.mp half0122_checked).1
theorem half0122_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0122.rows
    GramData.Hexagon.Block006.half0122Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0122Plan = true :=
  (Bool.and_eq_true_iff.mp half0122_checked).2

private theorem half0123_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block006.half0123, GramData.Hexagon.Block006.half0123Geometry, half0123, half0123Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0123_check : check GramData.Hexagon.Block006.half0123 GramData.Hexagon.Block006.half0123Geometry half0123 = true :=
  (Bool.and_eq_true_iff.mp half0123_checked).1
theorem half0123_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block006.half0123.rows
    GramData.Hexagon.Block006.half0123Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0123Plan = true :=
  (Bool.and_eq_true_iff.mp half0123_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block006
