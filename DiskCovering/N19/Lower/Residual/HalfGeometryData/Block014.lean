module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block014
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block014
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block014
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92y1#W-GujLI5*Gm@IND[.luCB]B6!:2(.gD/RiaMsHkukr+D-10KrFPgrKf8E6F1x+@lE@efSuI2OiQY@ld.ftKxPy.ZY2LTLaA0Lv:j3ITAyVmk*_0%O)MA#4,kgDF!0r(4~!5EF(1Q4#.$0-0Yo5ETQWdcW=_o^p*9kOfz=)x:)x],#GRcmkPb1y:+hHZ:6LOnW!/XIV:pW!=XS;1^ts0T94c%)kah2Q1&zP&%yu*c(9s]wM&d/:jM~DmiU%cT@Oz[HXuWBky9405b2Tu6HJdAOSd@fC@]Tq(D:,B%01:75=,_#/sR]$EDyPXj.Jp0u6ihYXB7z0H__.By.pDs:v-n4SRe=02LAfsE[nA0C4"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0245 : Certificate := decoded.getD 0 defaultCertificate
def half0245Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0246 : Certificate := decoded.getD 1 defaultCertificate
def half0246Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0247 : Certificate := decoded.getD 2 defaultCertificate
def half0247Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0248 : Certificate := decoded.getD 3 defaultCertificate
def half0248Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0249 : Certificate := decoded.getD 4 defaultCertificate
def half0249Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0250 : Certificate := decoded.getD 5 defaultCertificate
def half0250Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0251 : Certificate := decoded.getD 6 defaultCertificate
def half0251Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0252 : Certificate := decoded.getD 7 defaultCertificate
def half0252Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0253 : Certificate := decoded.getD 8 defaultCertificate
def half0253Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0254 : Certificate := decoded.getD 9 defaultCertificate
def half0254Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0255 : Certificate := decoded.getD 10 defaultCertificate
def half0255Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0256 : Certificate := decoded.getD 11 defaultCertificate
def half0256Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0257 : Certificate := decoded.getD 12 defaultCertificate
def half0257Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0258 : Certificate := decoded.getD 13 defaultCertificate
def half0258Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0259 : Certificate := decoded.getD 14 defaultCertificate
def half0259Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0260 : Certificate := decoded.getD 15 defaultCertificate
def half0260Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block014.half0245, GramData.Hexagon.Block014.half0245Geometry, half0245, half0245Plan⟩,
  ⟨GramData.Hexagon.Block014.half0246, GramData.Hexagon.Block014.half0246Geometry, half0246, half0246Plan⟩,
  ⟨GramData.Hexagon.Block014.half0247, GramData.Hexagon.Block014.half0247Geometry, half0247, half0247Plan⟩,
  ⟨GramData.Hexagon.Block014.half0248, GramData.Hexagon.Block014.half0248Geometry, half0248, half0248Plan⟩,
  ⟨GramData.Hexagon.Block014.half0249, GramData.Hexagon.Block014.half0249Geometry, half0249, half0249Plan⟩,
  ⟨GramData.Hexagon.Block014.half0250, GramData.Hexagon.Block014.half0250Geometry, half0250, half0250Plan⟩,
  ⟨GramData.Hexagon.Block014.half0251, GramData.Hexagon.Block014.half0251Geometry, half0251, half0251Plan⟩,
  ⟨GramData.Hexagon.Block014.half0252, GramData.Hexagon.Block014.half0252Geometry, half0252, half0252Plan⟩,
  ⟨GramData.Hexagon.Block014.half0253, GramData.Hexagon.Block014.half0253Geometry, half0253, half0253Plan⟩,
  ⟨GramData.Hexagon.Block014.half0254, GramData.Hexagon.Block014.half0254Geometry, half0254, half0254Plan⟩,
  ⟨GramData.Hexagon.Block014.half0255, GramData.Hexagon.Block014.half0255Geometry, half0255, half0255Plan⟩,
  ⟨GramData.Hexagon.Block014.half0256, GramData.Hexagon.Block014.half0256Geometry, half0256, half0256Plan⟩,
  ⟨GramData.Hexagon.Block014.half0257, GramData.Hexagon.Block014.half0257Geometry, half0257, half0257Plan⟩,
  ⟨GramData.Hexagon.Block014.half0258, GramData.Hexagon.Block014.half0258Geometry, half0258, half0258Plan⟩,
  ⟨GramData.Hexagon.Block014.half0259, GramData.Hexagon.Block014.half0259Geometry, half0259, half0259Plan⟩,
  ⟨GramData.Hexagon.Block014.half0260, GramData.Hexagon.Block014.half0260Geometry, half0260, half0260Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0245_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0245, GramData.Hexagon.Block014.half0245Geometry, half0245, half0245Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0245_check : check GramData.Hexagon.Block014.half0245 GramData.Hexagon.Block014.half0245Geometry half0245 = true :=
  (Bool.and_eq_true_iff.mp half0245_checked).1
theorem half0245_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0245.rows
    GramData.Hexagon.Block014.half0245Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0245Plan = true :=
  (Bool.and_eq_true_iff.mp half0245_checked).2

private theorem half0246_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0246, GramData.Hexagon.Block014.half0246Geometry, half0246, half0246Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0246_check : check GramData.Hexagon.Block014.half0246 GramData.Hexagon.Block014.half0246Geometry half0246 = true :=
  (Bool.and_eq_true_iff.mp half0246_checked).1
theorem half0246_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0246.rows
    GramData.Hexagon.Block014.half0246Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0246Plan = true :=
  (Bool.and_eq_true_iff.mp half0246_checked).2

private theorem half0247_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0247, GramData.Hexagon.Block014.half0247Geometry, half0247, half0247Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0247_check : check GramData.Hexagon.Block014.half0247 GramData.Hexagon.Block014.half0247Geometry half0247 = true :=
  (Bool.and_eq_true_iff.mp half0247_checked).1
theorem half0247_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0247.rows
    GramData.Hexagon.Block014.half0247Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0247Plan = true :=
  (Bool.and_eq_true_iff.mp half0247_checked).2

private theorem half0248_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0248, GramData.Hexagon.Block014.half0248Geometry, half0248, half0248Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0248_check : check GramData.Hexagon.Block014.half0248 GramData.Hexagon.Block014.half0248Geometry half0248 = true :=
  (Bool.and_eq_true_iff.mp half0248_checked).1
theorem half0248_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0248.rows
    GramData.Hexagon.Block014.half0248Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0248Plan = true :=
  (Bool.and_eq_true_iff.mp half0248_checked).2

private theorem half0249_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0249, GramData.Hexagon.Block014.half0249Geometry, half0249, half0249Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0249_check : check GramData.Hexagon.Block014.half0249 GramData.Hexagon.Block014.half0249Geometry half0249 = true :=
  (Bool.and_eq_true_iff.mp half0249_checked).1
theorem half0249_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0249.rows
    GramData.Hexagon.Block014.half0249Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0249Plan = true :=
  (Bool.and_eq_true_iff.mp half0249_checked).2

private theorem half0250_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0250, GramData.Hexagon.Block014.half0250Geometry, half0250, half0250Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0250_check : check GramData.Hexagon.Block014.half0250 GramData.Hexagon.Block014.half0250Geometry half0250 = true :=
  (Bool.and_eq_true_iff.mp half0250_checked).1
theorem half0250_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0250.rows
    GramData.Hexagon.Block014.half0250Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0250Plan = true :=
  (Bool.and_eq_true_iff.mp half0250_checked).2

private theorem half0251_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0251, GramData.Hexagon.Block014.half0251Geometry, half0251, half0251Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0251_check : check GramData.Hexagon.Block014.half0251 GramData.Hexagon.Block014.half0251Geometry half0251 = true :=
  (Bool.and_eq_true_iff.mp half0251_checked).1
theorem half0251_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0251.rows
    GramData.Hexagon.Block014.half0251Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0251Plan = true :=
  (Bool.and_eq_true_iff.mp half0251_checked).2

private theorem half0252_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0252, GramData.Hexagon.Block014.half0252Geometry, half0252, half0252Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0252_check : check GramData.Hexagon.Block014.half0252 GramData.Hexagon.Block014.half0252Geometry half0252 = true :=
  (Bool.and_eq_true_iff.mp half0252_checked).1
theorem half0252_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0252.rows
    GramData.Hexagon.Block014.half0252Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0252Plan = true :=
  (Bool.and_eq_true_iff.mp half0252_checked).2

private theorem half0253_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0253, GramData.Hexagon.Block014.half0253Geometry, half0253, half0253Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0253_check : check GramData.Hexagon.Block014.half0253 GramData.Hexagon.Block014.half0253Geometry half0253 = true :=
  (Bool.and_eq_true_iff.mp half0253_checked).1
theorem half0253_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0253.rows
    GramData.Hexagon.Block014.half0253Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0253Plan = true :=
  (Bool.and_eq_true_iff.mp half0253_checked).2

private theorem half0254_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0254, GramData.Hexagon.Block014.half0254Geometry, half0254, half0254Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0254_check : check GramData.Hexagon.Block014.half0254 GramData.Hexagon.Block014.half0254Geometry half0254 = true :=
  (Bool.and_eq_true_iff.mp half0254_checked).1
theorem half0254_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0254.rows
    GramData.Hexagon.Block014.half0254Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0254Plan = true :=
  (Bool.and_eq_true_iff.mp half0254_checked).2

private theorem half0255_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0255, GramData.Hexagon.Block014.half0255Geometry, half0255, half0255Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0255_check : check GramData.Hexagon.Block014.half0255 GramData.Hexagon.Block014.half0255Geometry half0255 = true :=
  (Bool.and_eq_true_iff.mp half0255_checked).1
theorem half0255_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0255.rows
    GramData.Hexagon.Block014.half0255Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0255Plan = true :=
  (Bool.and_eq_true_iff.mp half0255_checked).2

private theorem half0256_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0256, GramData.Hexagon.Block014.half0256Geometry, half0256, half0256Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0256_check : check GramData.Hexagon.Block014.half0256 GramData.Hexagon.Block014.half0256Geometry half0256 = true :=
  (Bool.and_eq_true_iff.mp half0256_checked).1
theorem half0256_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0256.rows
    GramData.Hexagon.Block014.half0256Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0256Plan = true :=
  (Bool.and_eq_true_iff.mp half0256_checked).2

private theorem half0257_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0257, GramData.Hexagon.Block014.half0257Geometry, half0257, half0257Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0257_check : check GramData.Hexagon.Block014.half0257 GramData.Hexagon.Block014.half0257Geometry half0257 = true :=
  (Bool.and_eq_true_iff.mp half0257_checked).1
theorem half0257_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0257.rows
    GramData.Hexagon.Block014.half0257Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0257Plan = true :=
  (Bool.and_eq_true_iff.mp half0257_checked).2

private theorem half0258_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0258, GramData.Hexagon.Block014.half0258Geometry, half0258, half0258Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0258_check : check GramData.Hexagon.Block014.half0258 GramData.Hexagon.Block014.half0258Geometry half0258 = true :=
  (Bool.and_eq_true_iff.mp half0258_checked).1
theorem half0258_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0258.rows
    GramData.Hexagon.Block014.half0258Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0258Plan = true :=
  (Bool.and_eq_true_iff.mp half0258_checked).2

private theorem half0259_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0259, GramData.Hexagon.Block014.half0259Geometry, half0259, half0259Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0259_check : check GramData.Hexagon.Block014.half0259 GramData.Hexagon.Block014.half0259Geometry half0259 = true :=
  (Bool.and_eq_true_iff.mp half0259_checked).1
theorem half0259_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0259.rows
    GramData.Hexagon.Block014.half0259Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0259Plan = true :=
  (Bool.and_eq_true_iff.mp half0259_checked).2

private theorem half0260_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block014.half0260, GramData.Hexagon.Block014.half0260Geometry, half0260, half0260Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0260_check : check GramData.Hexagon.Block014.half0260 GramData.Hexagon.Block014.half0260Geometry half0260 = true :=
  (Bool.and_eq_true_iff.mp half0260_checked).1
theorem half0260_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block014.half0260.rows
    GramData.Hexagon.Block014.half0260Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0260Plan = true :=
  (Bool.and_eq_true_iff.mp half0260_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block014
