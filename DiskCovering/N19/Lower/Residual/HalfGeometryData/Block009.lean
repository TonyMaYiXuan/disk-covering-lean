module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block009
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block009
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block009
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0W-GujLI5:Gm:)0&yH?qHoBEj;te?:%dW3(u3cmmWn-N0qMm;MQjO64ojJv~kU6DKnd!#ES91CMDh5]ojshNNb01jEd0,$wT1kg@6PT3h~0IK:cWE@-TWF@U)0&lXj*nth-9WtYqW6tV?Z!)Ei,%3aAniK%Z-ee?!fDD8LWoF1*K.I#_/88lG2r=~mRq.c(fdpg$Z(^5Bi:VGqk7Z[aO-0-zAQ2c40Z=Rf2nvDF1y;_?YYb5Uu1zn(wQ68u3W.S/PRx^JCP_5,&/5-Iq8.(J+1WCT7Pn^K]kSuK$)?mcI2D~+GF$*M01jE%0,$wTRnQ/Uf($;b-nD.9:nwVA%[pgITVgSu0Ko/&"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0162 : Certificate := decoded.getD 0 defaultCertificate
def half0162Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0163 : Certificate := decoded.getD 1 defaultCertificate
def half0163Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0164 : Certificate := decoded.getD 2 defaultCertificate
def half0164Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0165 : Certificate := decoded.getD 3 defaultCertificate
def half0165Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0166 : Certificate := decoded.getD 4 defaultCertificate
def half0166Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0167 : Certificate := decoded.getD 5 defaultCertificate
def half0167Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0168 : Certificate := decoded.getD 6 defaultCertificate
def half0168Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0169 : Certificate := decoded.getD 7 defaultCertificate
def half0169Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0170 : Certificate := decoded.getD 8 defaultCertificate
def half0170Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0171 : Certificate := decoded.getD 9 defaultCertificate
def half0171Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0172 : Certificate := decoded.getD 10 defaultCertificate
def half0172Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0173 : Certificate := decoded.getD 11 defaultCertificate
def half0173Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0174 : Certificate := decoded.getD 12 defaultCertificate
def half0174Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0175 : Certificate := decoded.getD 13 defaultCertificate
def half0175Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0176 : Certificate := decoded.getD 14 defaultCertificate
def half0176Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0177 : Certificate := decoded.getD 15 defaultCertificate
def half0177Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block009.half0162, GramData.Hexagon.Block009.half0162Geometry, half0162, half0162Plan⟩,
  ⟨GramData.Hexagon.Block009.half0163, GramData.Hexagon.Block009.half0163Geometry, half0163, half0163Plan⟩,
  ⟨GramData.Hexagon.Block009.half0164, GramData.Hexagon.Block009.half0164Geometry, half0164, half0164Plan⟩,
  ⟨GramData.Hexagon.Block009.half0165, GramData.Hexagon.Block009.half0165Geometry, half0165, half0165Plan⟩,
  ⟨GramData.Hexagon.Block009.half0166, GramData.Hexagon.Block009.half0166Geometry, half0166, half0166Plan⟩,
  ⟨GramData.Hexagon.Block009.half0167, GramData.Hexagon.Block009.half0167Geometry, half0167, half0167Plan⟩,
  ⟨GramData.Hexagon.Block009.half0168, GramData.Hexagon.Block009.half0168Geometry, half0168, half0168Plan⟩,
  ⟨GramData.Hexagon.Block009.half0169, GramData.Hexagon.Block009.half0169Geometry, half0169, half0169Plan⟩,
  ⟨GramData.Hexagon.Block009.half0170, GramData.Hexagon.Block009.half0170Geometry, half0170, half0170Plan⟩,
  ⟨GramData.Hexagon.Block009.half0171, GramData.Hexagon.Block009.half0171Geometry, half0171, half0171Plan⟩,
  ⟨GramData.Hexagon.Block009.half0172, GramData.Hexagon.Block009.half0172Geometry, half0172, half0172Plan⟩,
  ⟨GramData.Hexagon.Block009.half0173, GramData.Hexagon.Block009.half0173Geometry, half0173, half0173Plan⟩,
  ⟨GramData.Hexagon.Block009.half0174, GramData.Hexagon.Block009.half0174Geometry, half0174, half0174Plan⟩,
  ⟨GramData.Hexagon.Block009.half0175, GramData.Hexagon.Block009.half0175Geometry, half0175, half0175Plan⟩,
  ⟨GramData.Hexagon.Block009.half0176, GramData.Hexagon.Block009.half0176Geometry, half0176, half0176Plan⟩,
  ⟨GramData.Hexagon.Block009.half0177, GramData.Hexagon.Block009.half0177Geometry, half0177, half0177Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0162_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0162, GramData.Hexagon.Block009.half0162Geometry, half0162, half0162Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0162_check : check GramData.Hexagon.Block009.half0162 GramData.Hexagon.Block009.half0162Geometry half0162 = true :=
  (Bool.and_eq_true_iff.mp half0162_checked).1
theorem half0162_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0162.rows
    GramData.Hexagon.Block009.half0162Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0162Plan = true :=
  (Bool.and_eq_true_iff.mp half0162_checked).2

private theorem half0163_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0163, GramData.Hexagon.Block009.half0163Geometry, half0163, half0163Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0163_check : check GramData.Hexagon.Block009.half0163 GramData.Hexagon.Block009.half0163Geometry half0163 = true :=
  (Bool.and_eq_true_iff.mp half0163_checked).1
theorem half0163_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0163.rows
    GramData.Hexagon.Block009.half0163Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0163Plan = true :=
  (Bool.and_eq_true_iff.mp half0163_checked).2

private theorem half0164_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0164, GramData.Hexagon.Block009.half0164Geometry, half0164, half0164Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0164_check : check GramData.Hexagon.Block009.half0164 GramData.Hexagon.Block009.half0164Geometry half0164 = true :=
  (Bool.and_eq_true_iff.mp half0164_checked).1
theorem half0164_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0164.rows
    GramData.Hexagon.Block009.half0164Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0164Plan = true :=
  (Bool.and_eq_true_iff.mp half0164_checked).2

private theorem half0165_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0165, GramData.Hexagon.Block009.half0165Geometry, half0165, half0165Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0165_check : check GramData.Hexagon.Block009.half0165 GramData.Hexagon.Block009.half0165Geometry half0165 = true :=
  (Bool.and_eq_true_iff.mp half0165_checked).1
theorem half0165_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0165.rows
    GramData.Hexagon.Block009.half0165Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0165Plan = true :=
  (Bool.and_eq_true_iff.mp half0165_checked).2

private theorem half0166_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0166, GramData.Hexagon.Block009.half0166Geometry, half0166, half0166Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0166_check : check GramData.Hexagon.Block009.half0166 GramData.Hexagon.Block009.half0166Geometry half0166 = true :=
  (Bool.and_eq_true_iff.mp half0166_checked).1
theorem half0166_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0166.rows
    GramData.Hexagon.Block009.half0166Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0166Plan = true :=
  (Bool.and_eq_true_iff.mp half0166_checked).2

private theorem half0167_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0167, GramData.Hexagon.Block009.half0167Geometry, half0167, half0167Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0167_check : check GramData.Hexagon.Block009.half0167 GramData.Hexagon.Block009.half0167Geometry half0167 = true :=
  (Bool.and_eq_true_iff.mp half0167_checked).1
theorem half0167_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0167.rows
    GramData.Hexagon.Block009.half0167Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0167Plan = true :=
  (Bool.and_eq_true_iff.mp half0167_checked).2

private theorem half0168_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0168, GramData.Hexagon.Block009.half0168Geometry, half0168, half0168Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0168_check : check GramData.Hexagon.Block009.half0168 GramData.Hexagon.Block009.half0168Geometry half0168 = true :=
  (Bool.and_eq_true_iff.mp half0168_checked).1
theorem half0168_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0168.rows
    GramData.Hexagon.Block009.half0168Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0168Plan = true :=
  (Bool.and_eq_true_iff.mp half0168_checked).2

private theorem half0169_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0169, GramData.Hexagon.Block009.half0169Geometry, half0169, half0169Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0169_check : check GramData.Hexagon.Block009.half0169 GramData.Hexagon.Block009.half0169Geometry half0169 = true :=
  (Bool.and_eq_true_iff.mp half0169_checked).1
theorem half0169_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0169.rows
    GramData.Hexagon.Block009.half0169Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0169Plan = true :=
  (Bool.and_eq_true_iff.mp half0169_checked).2

private theorem half0170_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0170, GramData.Hexagon.Block009.half0170Geometry, half0170, half0170Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0170_check : check GramData.Hexagon.Block009.half0170 GramData.Hexagon.Block009.half0170Geometry half0170 = true :=
  (Bool.and_eq_true_iff.mp half0170_checked).1
theorem half0170_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0170.rows
    GramData.Hexagon.Block009.half0170Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0170Plan = true :=
  (Bool.and_eq_true_iff.mp half0170_checked).2

private theorem half0171_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0171, GramData.Hexagon.Block009.half0171Geometry, half0171, half0171Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0171_check : check GramData.Hexagon.Block009.half0171 GramData.Hexagon.Block009.half0171Geometry half0171 = true :=
  (Bool.and_eq_true_iff.mp half0171_checked).1
theorem half0171_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0171.rows
    GramData.Hexagon.Block009.half0171Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0171Plan = true :=
  (Bool.and_eq_true_iff.mp half0171_checked).2

private theorem half0172_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0172, GramData.Hexagon.Block009.half0172Geometry, half0172, half0172Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0172_check : check GramData.Hexagon.Block009.half0172 GramData.Hexagon.Block009.half0172Geometry half0172 = true :=
  (Bool.and_eq_true_iff.mp half0172_checked).1
theorem half0172_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0172.rows
    GramData.Hexagon.Block009.half0172Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0172Plan = true :=
  (Bool.and_eq_true_iff.mp half0172_checked).2

private theorem half0173_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0173, GramData.Hexagon.Block009.half0173Geometry, half0173, half0173Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0173_check : check GramData.Hexagon.Block009.half0173 GramData.Hexagon.Block009.half0173Geometry half0173 = true :=
  (Bool.and_eq_true_iff.mp half0173_checked).1
theorem half0173_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0173.rows
    GramData.Hexagon.Block009.half0173Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0173Plan = true :=
  (Bool.and_eq_true_iff.mp half0173_checked).2

private theorem half0174_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0174, GramData.Hexagon.Block009.half0174Geometry, half0174, half0174Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0174_check : check GramData.Hexagon.Block009.half0174 GramData.Hexagon.Block009.half0174Geometry half0174 = true :=
  (Bool.and_eq_true_iff.mp half0174_checked).1
theorem half0174_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0174.rows
    GramData.Hexagon.Block009.half0174Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0174Plan = true :=
  (Bool.and_eq_true_iff.mp half0174_checked).2

private theorem half0175_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0175, GramData.Hexagon.Block009.half0175Geometry, half0175, half0175Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0175_check : check GramData.Hexagon.Block009.half0175 GramData.Hexagon.Block009.half0175Geometry half0175 = true :=
  (Bool.and_eq_true_iff.mp half0175_checked).1
theorem half0175_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0175.rows
    GramData.Hexagon.Block009.half0175Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0175Plan = true :=
  (Bool.and_eq_true_iff.mp half0175_checked).2

private theorem half0176_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0176, GramData.Hexagon.Block009.half0176Geometry, half0176, half0176Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0176_check : check GramData.Hexagon.Block009.half0176 GramData.Hexagon.Block009.half0176Geometry half0176 = true :=
  (Bool.and_eq_true_iff.mp half0176_checked).1
theorem half0176_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0176.rows
    GramData.Hexagon.Block009.half0176Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0176Plan = true :=
  (Bool.and_eq_true_iff.mp half0176_checked).2

private theorem half0177_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block009.half0177, GramData.Hexagon.Block009.half0177Geometry, half0177, half0177Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0177_check : check GramData.Hexagon.Block009.half0177 GramData.Hexagon.Block009.half0177Geometry half0177 = true :=
  (Bool.and_eq_true_iff.mp half0177_checked).1
theorem half0177_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block009.half0177.rows
    GramData.Hexagon.Block009.half0177Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0177Plan = true :=
  (Bool.and_eq_true_iff.mp half0177_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block009
