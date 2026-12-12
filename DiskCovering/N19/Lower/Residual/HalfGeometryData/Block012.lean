module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block012
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block012
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block012
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UB/2XEh%lLI5-0Fh4K]Zq^m&-zba,b(+kpfi7I00LV~;jXsFLMjeB$YqQlr5VHJ$L6oV0%dPI&uXKfE2LjsVY(PZI@)v&_8-_6MQobZn3W3o9Z/^h/gWzS$0-kaJNdgGST_DC4%FU3PTrdDKVD3VI[o,)/yv8d[0wV$lR&0g9Di]=(0Z/*sSN,L&:41!]095,~1R#GI%r6YVuvj]$yFFcYaiq+M47/gCoxWD^K-k$RK.EIdpg]x$5[Y4ymp,Nd,l2asCVc;_3@C8TpI:m.-aW?FUG.iy.~jxj85^1Ep;?LAbU-+zAc6v*Kmk+G1W.wuOvB-QKw-a2toqyJ85Pr.gaqRR04fkRu:nvzv~l3W!)P0f830uJY]sy~fdq/G01"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0213 : Certificate := decoded.getD 0 defaultCertificate
def half0213Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0214 : Certificate := decoded.getD 1 defaultCertificate
def half0214Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0215 : Certificate := decoded.getD 2 defaultCertificate
def half0215Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0216 : Certificate := decoded.getD 3 defaultCertificate
def half0216Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0217 : Certificate := decoded.getD 4 defaultCertificate
def half0217Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0218 : Certificate := decoded.getD 5 defaultCertificate
def half0218Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0219 : Certificate := decoded.getD 6 defaultCertificate
def half0219Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0220 : Certificate := decoded.getD 7 defaultCertificate
def half0220Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0221 : Certificate := decoded.getD 8 defaultCertificate
def half0221Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0222 : Certificate := decoded.getD 9 defaultCertificate
def half0222Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0223 : Certificate := decoded.getD 10 defaultCertificate
def half0223Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0224 : Certificate := decoded.getD 11 defaultCertificate
def half0224Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0225 : Certificate := decoded.getD 12 defaultCertificate
def half0225Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0226 : Certificate := decoded.getD 13 defaultCertificate
def half0226Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0227 : Certificate := decoded.getD 14 defaultCertificate
def half0227Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0228 : Certificate := decoded.getD 15 defaultCertificate
def half0228Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block012.half0213, GramData.Hexagon.Block012.half0213Geometry, half0213, half0213Plan⟩,
  ⟨GramData.Hexagon.Block012.half0214, GramData.Hexagon.Block012.half0214Geometry, half0214, half0214Plan⟩,
  ⟨GramData.Hexagon.Block012.half0215, GramData.Hexagon.Block012.half0215Geometry, half0215, half0215Plan⟩,
  ⟨GramData.Hexagon.Block012.half0216, GramData.Hexagon.Block012.half0216Geometry, half0216, half0216Plan⟩,
  ⟨GramData.Hexagon.Block012.half0217, GramData.Hexagon.Block012.half0217Geometry, half0217, half0217Plan⟩,
  ⟨GramData.Hexagon.Block012.half0218, GramData.Hexagon.Block012.half0218Geometry, half0218, half0218Plan⟩,
  ⟨GramData.Hexagon.Block012.half0219, GramData.Hexagon.Block012.half0219Geometry, half0219, half0219Plan⟩,
  ⟨GramData.Hexagon.Block012.half0220, GramData.Hexagon.Block012.half0220Geometry, half0220, half0220Plan⟩,
  ⟨GramData.Hexagon.Block012.half0221, GramData.Hexagon.Block012.half0221Geometry, half0221, half0221Plan⟩,
  ⟨GramData.Hexagon.Block012.half0222, GramData.Hexagon.Block012.half0222Geometry, half0222, half0222Plan⟩,
  ⟨GramData.Hexagon.Block012.half0223, GramData.Hexagon.Block012.half0223Geometry, half0223, half0223Plan⟩,
  ⟨GramData.Hexagon.Block012.half0224, GramData.Hexagon.Block012.half0224Geometry, half0224, half0224Plan⟩,
  ⟨GramData.Hexagon.Block012.half0225, GramData.Hexagon.Block012.half0225Geometry, half0225, half0225Plan⟩,
  ⟨GramData.Hexagon.Block012.half0226, GramData.Hexagon.Block012.half0226Geometry, half0226, half0226Plan⟩,
  ⟨GramData.Hexagon.Block012.half0227, GramData.Hexagon.Block012.half0227Geometry, half0227, half0227Plan⟩,
  ⟨GramData.Hexagon.Block012.half0228, GramData.Hexagon.Block012.half0228Geometry, half0228, half0228Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0213_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0213, GramData.Hexagon.Block012.half0213Geometry, half0213, half0213Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0213_check : check GramData.Hexagon.Block012.half0213 GramData.Hexagon.Block012.half0213Geometry half0213 = true :=
  (Bool.and_eq_true_iff.mp half0213_checked).1
theorem half0213_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0213.rows
    GramData.Hexagon.Block012.half0213Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0213Plan = true :=
  (Bool.and_eq_true_iff.mp half0213_checked).2

private theorem half0214_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0214, GramData.Hexagon.Block012.half0214Geometry, half0214, half0214Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0214_check : check GramData.Hexagon.Block012.half0214 GramData.Hexagon.Block012.half0214Geometry half0214 = true :=
  (Bool.and_eq_true_iff.mp half0214_checked).1
theorem half0214_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0214.rows
    GramData.Hexagon.Block012.half0214Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0214Plan = true :=
  (Bool.and_eq_true_iff.mp half0214_checked).2

private theorem half0215_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0215, GramData.Hexagon.Block012.half0215Geometry, half0215, half0215Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0215_check : check GramData.Hexagon.Block012.half0215 GramData.Hexagon.Block012.half0215Geometry half0215 = true :=
  (Bool.and_eq_true_iff.mp half0215_checked).1
theorem half0215_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0215.rows
    GramData.Hexagon.Block012.half0215Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0215Plan = true :=
  (Bool.and_eq_true_iff.mp half0215_checked).2

private theorem half0216_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0216, GramData.Hexagon.Block012.half0216Geometry, half0216, half0216Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0216_check : check GramData.Hexagon.Block012.half0216 GramData.Hexagon.Block012.half0216Geometry half0216 = true :=
  (Bool.and_eq_true_iff.mp half0216_checked).1
theorem half0216_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0216.rows
    GramData.Hexagon.Block012.half0216Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0216Plan = true :=
  (Bool.and_eq_true_iff.mp half0216_checked).2

private theorem half0217_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0217, GramData.Hexagon.Block012.half0217Geometry, half0217, half0217Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0217_check : check GramData.Hexagon.Block012.half0217 GramData.Hexagon.Block012.half0217Geometry half0217 = true :=
  (Bool.and_eq_true_iff.mp half0217_checked).1
theorem half0217_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0217.rows
    GramData.Hexagon.Block012.half0217Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0217Plan = true :=
  (Bool.and_eq_true_iff.mp half0217_checked).2

private theorem half0218_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0218, GramData.Hexagon.Block012.half0218Geometry, half0218, half0218Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0218_check : check GramData.Hexagon.Block012.half0218 GramData.Hexagon.Block012.half0218Geometry half0218 = true :=
  (Bool.and_eq_true_iff.mp half0218_checked).1
theorem half0218_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0218.rows
    GramData.Hexagon.Block012.half0218Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0218Plan = true :=
  (Bool.and_eq_true_iff.mp half0218_checked).2

private theorem half0219_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0219, GramData.Hexagon.Block012.half0219Geometry, half0219, half0219Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0219_check : check GramData.Hexagon.Block012.half0219 GramData.Hexagon.Block012.half0219Geometry half0219 = true :=
  (Bool.and_eq_true_iff.mp half0219_checked).1
theorem half0219_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0219.rows
    GramData.Hexagon.Block012.half0219Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0219Plan = true :=
  (Bool.and_eq_true_iff.mp half0219_checked).2

private theorem half0220_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0220, GramData.Hexagon.Block012.half0220Geometry, half0220, half0220Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0220_check : check GramData.Hexagon.Block012.half0220 GramData.Hexagon.Block012.half0220Geometry half0220 = true :=
  (Bool.and_eq_true_iff.mp half0220_checked).1
theorem half0220_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0220.rows
    GramData.Hexagon.Block012.half0220Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0220Plan = true :=
  (Bool.and_eq_true_iff.mp half0220_checked).2

private theorem half0221_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0221, GramData.Hexagon.Block012.half0221Geometry, half0221, half0221Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0221_check : check GramData.Hexagon.Block012.half0221 GramData.Hexagon.Block012.half0221Geometry half0221 = true :=
  (Bool.and_eq_true_iff.mp half0221_checked).1
theorem half0221_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0221.rows
    GramData.Hexagon.Block012.half0221Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0221Plan = true :=
  (Bool.and_eq_true_iff.mp half0221_checked).2

private theorem half0222_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0222, GramData.Hexagon.Block012.half0222Geometry, half0222, half0222Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0222_check : check GramData.Hexagon.Block012.half0222 GramData.Hexagon.Block012.half0222Geometry half0222 = true :=
  (Bool.and_eq_true_iff.mp half0222_checked).1
theorem half0222_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0222.rows
    GramData.Hexagon.Block012.half0222Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0222Plan = true :=
  (Bool.and_eq_true_iff.mp half0222_checked).2

private theorem half0223_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0223, GramData.Hexagon.Block012.half0223Geometry, half0223, half0223Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0223_check : check GramData.Hexagon.Block012.half0223 GramData.Hexagon.Block012.half0223Geometry half0223 = true :=
  (Bool.and_eq_true_iff.mp half0223_checked).1
theorem half0223_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0223.rows
    GramData.Hexagon.Block012.half0223Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0223Plan = true :=
  (Bool.and_eq_true_iff.mp half0223_checked).2

private theorem half0224_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0224, GramData.Hexagon.Block012.half0224Geometry, half0224, half0224Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0224_check : check GramData.Hexagon.Block012.half0224 GramData.Hexagon.Block012.half0224Geometry half0224 = true :=
  (Bool.and_eq_true_iff.mp half0224_checked).1
theorem half0224_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0224.rows
    GramData.Hexagon.Block012.half0224Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0224Plan = true :=
  (Bool.and_eq_true_iff.mp half0224_checked).2

private theorem half0225_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0225, GramData.Hexagon.Block012.half0225Geometry, half0225, half0225Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0225_check : check GramData.Hexagon.Block012.half0225 GramData.Hexagon.Block012.half0225Geometry half0225 = true :=
  (Bool.and_eq_true_iff.mp half0225_checked).1
theorem half0225_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0225.rows
    GramData.Hexagon.Block012.half0225Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0225Plan = true :=
  (Bool.and_eq_true_iff.mp half0225_checked).2

private theorem half0226_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0226, GramData.Hexagon.Block012.half0226Geometry, half0226, half0226Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0226_check : check GramData.Hexagon.Block012.half0226 GramData.Hexagon.Block012.half0226Geometry half0226 = true :=
  (Bool.and_eq_true_iff.mp half0226_checked).1
theorem half0226_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0226.rows
    GramData.Hexagon.Block012.half0226Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0226Plan = true :=
  (Bool.and_eq_true_iff.mp half0226_checked).2

private theorem half0227_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0227, GramData.Hexagon.Block012.half0227Geometry, half0227, half0227Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0227_check : check GramData.Hexagon.Block012.half0227 GramData.Hexagon.Block012.half0227Geometry half0227 = true :=
  (Bool.and_eq_true_iff.mp half0227_checked).1
theorem half0227_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0227.rows
    GramData.Hexagon.Block012.half0227Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0227Plan = true :=
  (Bool.and_eq_true_iff.mp half0227_checked).2

private theorem half0228_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block012.half0228, GramData.Hexagon.Block012.half0228Geometry, half0228, half0228Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0228_check : check GramData.Hexagon.Block012.half0228 GramData.Hexagon.Block012.half0228Geometry half0228 = true :=
  (Bool.and_eq_true_iff.mp half0228_checked).1
theorem half0228_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block012.half0228.rows
    GramData.Hexagon.Block012.half0228Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0228Plan = true :=
  (Bool.and_eq_true_iff.mp half0228_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block012
