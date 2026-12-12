module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block023
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block023
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block023
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(1@A/%9UL1NMPnZxLI5-Fm:)m_yH?qH&HYUD6n]+0+ka))0Kda8q!1zC0j?NqLlP~NF&4H;Iij3TAqG,wlP)X%mc7yyEF24CWE@-svJ++0ASzi^8GhT?VDJDkC~w#;7R5T$n[K;0))U,[WbdUT;oA2+0&u[o7eEF/Dp??w0,$anMr3YczCIaL0IK)F*g%3Z]Y.a^PyjN[xs=EY9(Pp1rM4n#1cSUc8%6]ZR3Iw^1wh-Yt6*&e1Nfi.A;64nP~M~vHIxCao6[Cj]dkO[GL=zpcGrNa1$f^AAb.j+Kmk;IgxZ4;Mh)~~7?_OzSOBPy1w;;wjiALKEm;W%tEdf)0H__]M1aLu1Bb"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0392 : Certificate := decoded.getD 0 defaultCertificate
def half0392Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0393 : Certificate := decoded.getD 1 defaultCertificate
def half0393Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0394 : Certificate := decoded.getD 2 defaultCertificate
def half0394Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0395 : Certificate := decoded.getD 3 defaultCertificate
def half0395Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0396 : Certificate := decoded.getD 4 defaultCertificate
def half0396Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0397 : Certificate := decoded.getD 5 defaultCertificate
def half0397Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0398 : Certificate := decoded.getD 6 defaultCertificate
def half0398Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0399 : Certificate := decoded.getD 7 defaultCertificate
def half0399Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0400 : Certificate := decoded.getD 8 defaultCertificate
def half0400Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0401 : Certificate := decoded.getD 9 defaultCertificate
def half0401Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0402 : Certificate := decoded.getD 10 defaultCertificate
def half0402Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0403 : Certificate := decoded.getD 11 defaultCertificate
def half0403Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0404 : Certificate := decoded.getD 12 defaultCertificate
def half0404Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0405 : Certificate := decoded.getD 13 defaultCertificate
def half0405Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0406 : Certificate := decoded.getD 14 defaultCertificate
def half0406Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0407 : Certificate := decoded.getD 15 defaultCertificate
def half0407Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block023.half0392, GramData.Hexagon.Block023.half0392Geometry, half0392, half0392Plan⟩,
  ⟨GramData.Hexagon.Block023.half0393, GramData.Hexagon.Block023.half0393Geometry, half0393, half0393Plan⟩,
  ⟨GramData.Hexagon.Block023.half0394, GramData.Hexagon.Block023.half0394Geometry, half0394, half0394Plan⟩,
  ⟨GramData.Hexagon.Block023.half0395, GramData.Hexagon.Block023.half0395Geometry, half0395, half0395Plan⟩,
  ⟨GramData.Hexagon.Block023.half0396, GramData.Hexagon.Block023.half0396Geometry, half0396, half0396Plan⟩,
  ⟨GramData.Hexagon.Block023.half0397, GramData.Hexagon.Block023.half0397Geometry, half0397, half0397Plan⟩,
  ⟨GramData.Hexagon.Block023.half0398, GramData.Hexagon.Block023.half0398Geometry, half0398, half0398Plan⟩,
  ⟨GramData.Hexagon.Block023.half0399, GramData.Hexagon.Block023.half0399Geometry, half0399, half0399Plan⟩,
  ⟨GramData.Hexagon.Block023.half0400, GramData.Hexagon.Block023.half0400Geometry, half0400, half0400Plan⟩,
  ⟨GramData.Hexagon.Block023.half0401, GramData.Hexagon.Block023.half0401Geometry, half0401, half0401Plan⟩,
  ⟨GramData.Hexagon.Block023.half0402, GramData.Hexagon.Block023.half0402Geometry, half0402, half0402Plan⟩,
  ⟨GramData.Hexagon.Block023.half0403, GramData.Hexagon.Block023.half0403Geometry, half0403, half0403Plan⟩,
  ⟨GramData.Hexagon.Block023.half0404, GramData.Hexagon.Block023.half0404Geometry, half0404, half0404Plan⟩,
  ⟨GramData.Hexagon.Block023.half0405, GramData.Hexagon.Block023.half0405Geometry, half0405, half0405Plan⟩,
  ⟨GramData.Hexagon.Block023.half0406, GramData.Hexagon.Block023.half0406Geometry, half0406, half0406Plan⟩,
  ⟨GramData.Hexagon.Block023.half0407, GramData.Hexagon.Block023.half0407Geometry, half0407, half0407Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0392_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0392, GramData.Hexagon.Block023.half0392Geometry, half0392, half0392Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0392_check : check GramData.Hexagon.Block023.half0392 GramData.Hexagon.Block023.half0392Geometry half0392 = true :=
  (Bool.and_eq_true_iff.mp half0392_checked).1
theorem half0392_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0392.rows
    GramData.Hexagon.Block023.half0392Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0392Plan = true :=
  (Bool.and_eq_true_iff.mp half0392_checked).2

private theorem half0393_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0393, GramData.Hexagon.Block023.half0393Geometry, half0393, half0393Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0393_check : check GramData.Hexagon.Block023.half0393 GramData.Hexagon.Block023.half0393Geometry half0393 = true :=
  (Bool.and_eq_true_iff.mp half0393_checked).1
theorem half0393_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0393.rows
    GramData.Hexagon.Block023.half0393Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0393Plan = true :=
  (Bool.and_eq_true_iff.mp half0393_checked).2

private theorem half0394_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0394, GramData.Hexagon.Block023.half0394Geometry, half0394, half0394Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0394_check : check GramData.Hexagon.Block023.half0394 GramData.Hexagon.Block023.half0394Geometry half0394 = true :=
  (Bool.and_eq_true_iff.mp half0394_checked).1
theorem half0394_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0394.rows
    GramData.Hexagon.Block023.half0394Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0394Plan = true :=
  (Bool.and_eq_true_iff.mp half0394_checked).2

private theorem half0395_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0395, GramData.Hexagon.Block023.half0395Geometry, half0395, half0395Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0395_check : check GramData.Hexagon.Block023.half0395 GramData.Hexagon.Block023.half0395Geometry half0395 = true :=
  (Bool.and_eq_true_iff.mp half0395_checked).1
theorem half0395_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0395.rows
    GramData.Hexagon.Block023.half0395Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0395Plan = true :=
  (Bool.and_eq_true_iff.mp half0395_checked).2

private theorem half0396_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0396, GramData.Hexagon.Block023.half0396Geometry, half0396, half0396Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0396_check : check GramData.Hexagon.Block023.half0396 GramData.Hexagon.Block023.half0396Geometry half0396 = true :=
  (Bool.and_eq_true_iff.mp half0396_checked).1
theorem half0396_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0396.rows
    GramData.Hexagon.Block023.half0396Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0396Plan = true :=
  (Bool.and_eq_true_iff.mp half0396_checked).2

private theorem half0397_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0397, GramData.Hexagon.Block023.half0397Geometry, half0397, half0397Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0397_check : check GramData.Hexagon.Block023.half0397 GramData.Hexagon.Block023.half0397Geometry half0397 = true :=
  (Bool.and_eq_true_iff.mp half0397_checked).1
theorem half0397_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0397.rows
    GramData.Hexagon.Block023.half0397Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0397Plan = true :=
  (Bool.and_eq_true_iff.mp half0397_checked).2

private theorem half0398_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0398, GramData.Hexagon.Block023.half0398Geometry, half0398, half0398Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0398_check : check GramData.Hexagon.Block023.half0398 GramData.Hexagon.Block023.half0398Geometry half0398 = true :=
  (Bool.and_eq_true_iff.mp half0398_checked).1
theorem half0398_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0398.rows
    GramData.Hexagon.Block023.half0398Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0398Plan = true :=
  (Bool.and_eq_true_iff.mp half0398_checked).2

private theorem half0399_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0399, GramData.Hexagon.Block023.half0399Geometry, half0399, half0399Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0399_check : check GramData.Hexagon.Block023.half0399 GramData.Hexagon.Block023.half0399Geometry half0399 = true :=
  (Bool.and_eq_true_iff.mp half0399_checked).1
theorem half0399_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0399.rows
    GramData.Hexagon.Block023.half0399Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0399Plan = true :=
  (Bool.and_eq_true_iff.mp half0399_checked).2

private theorem half0400_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0400, GramData.Hexagon.Block023.half0400Geometry, half0400, half0400Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0400_check : check GramData.Hexagon.Block023.half0400 GramData.Hexagon.Block023.half0400Geometry half0400 = true :=
  (Bool.and_eq_true_iff.mp half0400_checked).1
theorem half0400_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0400.rows
    GramData.Hexagon.Block023.half0400Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0400Plan = true :=
  (Bool.and_eq_true_iff.mp half0400_checked).2

private theorem half0401_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0401, GramData.Hexagon.Block023.half0401Geometry, half0401, half0401Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0401_check : check GramData.Hexagon.Block023.half0401 GramData.Hexagon.Block023.half0401Geometry half0401 = true :=
  (Bool.and_eq_true_iff.mp half0401_checked).1
theorem half0401_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0401.rows
    GramData.Hexagon.Block023.half0401Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0401Plan = true :=
  (Bool.and_eq_true_iff.mp half0401_checked).2

private theorem half0402_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0402, GramData.Hexagon.Block023.half0402Geometry, half0402, half0402Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0402_check : check GramData.Hexagon.Block023.half0402 GramData.Hexagon.Block023.half0402Geometry half0402 = true :=
  (Bool.and_eq_true_iff.mp half0402_checked).1
theorem half0402_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0402.rows
    GramData.Hexagon.Block023.half0402Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0402Plan = true :=
  (Bool.and_eq_true_iff.mp half0402_checked).2

private theorem half0403_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0403, GramData.Hexagon.Block023.half0403Geometry, half0403, half0403Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0403_check : check GramData.Hexagon.Block023.half0403 GramData.Hexagon.Block023.half0403Geometry half0403 = true :=
  (Bool.and_eq_true_iff.mp half0403_checked).1
theorem half0403_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0403.rows
    GramData.Hexagon.Block023.half0403Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0403Plan = true :=
  (Bool.and_eq_true_iff.mp half0403_checked).2

private theorem half0404_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0404, GramData.Hexagon.Block023.half0404Geometry, half0404, half0404Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0404_check : check GramData.Hexagon.Block023.half0404 GramData.Hexagon.Block023.half0404Geometry half0404 = true :=
  (Bool.and_eq_true_iff.mp half0404_checked).1
theorem half0404_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0404.rows
    GramData.Hexagon.Block023.half0404Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0404Plan = true :=
  (Bool.and_eq_true_iff.mp half0404_checked).2

private theorem half0405_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0405, GramData.Hexagon.Block023.half0405Geometry, half0405, half0405Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0405_check : check GramData.Hexagon.Block023.half0405 GramData.Hexagon.Block023.half0405Geometry half0405 = true :=
  (Bool.and_eq_true_iff.mp half0405_checked).1
theorem half0405_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0405.rows
    GramData.Hexagon.Block023.half0405Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0405Plan = true :=
  (Bool.and_eq_true_iff.mp half0405_checked).2

private theorem half0406_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0406, GramData.Hexagon.Block023.half0406Geometry, half0406, half0406Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0406_check : check GramData.Hexagon.Block023.half0406 GramData.Hexagon.Block023.half0406Geometry half0406 = true :=
  (Bool.and_eq_true_iff.mp half0406_checked).1
theorem half0406_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0406.rows
    GramData.Hexagon.Block023.half0406Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0406Plan = true :=
  (Bool.and_eq_true_iff.mp half0406_checked).2

private theorem half0407_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block023.half0407, GramData.Hexagon.Block023.half0407Geometry, half0407, half0407Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0407_check : check GramData.Hexagon.Block023.half0407 GramData.Hexagon.Block023.half0407Geometry half0407 = true :=
  (Bool.and_eq_true_iff.mp half0407_checked).1
theorem half0407_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block023.half0407.rows
    GramData.Hexagon.Block023.half0407Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0407Plan = true :=
  (Bool.and_eq_true_iff.mp half0407_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block023
