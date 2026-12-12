module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block011
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block011
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block011
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0XEh%kLI5-FFh4K]cCI7YH_x^)QT-P3ZTpvC1?*1cK:]BD2D/ApYK[@#Xs76YgCv?HmlgjIUg,+S2Ljm34oYOp33BQ(6)ddTzisOf@y8FUJJ:N[u_,xZF*jvzeJLNHXix(uh61N=05T90%FU3rfzbg]$lQnu@++Szr]4zn0tm.gWMB(n0hVv,RC3z=,B81(rd#ZJ5J(DetRQU^&-d^=+6W4PKm^?~5JCs:kU)pb0j^N;m*2INv*Q-gm_^_@0-tMXfmz#L3XB!wPe6hI3]e0D$hi+]C=2!HM1aLS1_VS/vj8e2mnWTO3K0+;!P5j$:Yp&Y:$QR~qZx+!!*1-,t:@tdP**#A0gwQkp%DU*9S][^c_Re$MoZQIeXR7r1SXC"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0194 : Certificate := decoded.getD 0 defaultCertificate
def half0194Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0195 : Certificate := decoded.getD 1 defaultCertificate
def half0195Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0196 : Certificate := decoded.getD 2 defaultCertificate
def half0196Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0197 : Certificate := decoded.getD 3 defaultCertificate
def half0197Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0198 : Certificate := decoded.getD 4 defaultCertificate
def half0198Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0199 : Certificate := decoded.getD 5 defaultCertificate
def half0199Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0200 : Certificate := decoded.getD 6 defaultCertificate
def half0200Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0201 : Certificate := decoded.getD 7 defaultCertificate
def half0201Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0202 : Certificate := decoded.getD 8 defaultCertificate
def half0202Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0203 : Certificate := decoded.getD 9 defaultCertificate
def half0203Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0204 : Certificate := decoded.getD 10 defaultCertificate
def half0204Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0205 : Certificate := decoded.getD 11 defaultCertificate
def half0205Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0206 : Certificate := decoded.getD 12 defaultCertificate
def half0206Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0210 : Certificate := decoded.getD 13 defaultCertificate
def half0210Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0211 : Certificate := decoded.getD 14 defaultCertificate
def half0211Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0212 : Certificate := decoded.getD 15 defaultCertificate
def half0212Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block011.half0194, GramData.Hexagon.Block011.half0194Geometry, half0194, half0194Plan⟩,
  ⟨GramData.Hexagon.Block011.half0195, GramData.Hexagon.Block011.half0195Geometry, half0195, half0195Plan⟩,
  ⟨GramData.Hexagon.Block011.half0196, GramData.Hexagon.Block011.half0196Geometry, half0196, half0196Plan⟩,
  ⟨GramData.Hexagon.Block011.half0197, GramData.Hexagon.Block011.half0197Geometry, half0197, half0197Plan⟩,
  ⟨GramData.Hexagon.Block011.half0198, GramData.Hexagon.Block011.half0198Geometry, half0198, half0198Plan⟩,
  ⟨GramData.Hexagon.Block011.half0199, GramData.Hexagon.Block011.half0199Geometry, half0199, half0199Plan⟩,
  ⟨GramData.Hexagon.Block011.half0200, GramData.Hexagon.Block011.half0200Geometry, half0200, half0200Plan⟩,
  ⟨GramData.Hexagon.Block011.half0201, GramData.Hexagon.Block011.half0201Geometry, half0201, half0201Plan⟩,
  ⟨GramData.Hexagon.Block011.half0202, GramData.Hexagon.Block011.half0202Geometry, half0202, half0202Plan⟩,
  ⟨GramData.Hexagon.Block011.half0203, GramData.Hexagon.Block011.half0203Geometry, half0203, half0203Plan⟩,
  ⟨GramData.Hexagon.Block011.half0204, GramData.Hexagon.Block011.half0204Geometry, half0204, half0204Plan⟩,
  ⟨GramData.Hexagon.Block011.half0205, GramData.Hexagon.Block011.half0205Geometry, half0205, half0205Plan⟩,
  ⟨GramData.Hexagon.Block011.half0206, GramData.Hexagon.Block011.half0206Geometry, half0206, half0206Plan⟩,
  ⟨GramData.Hexagon.Block011.half0210, GramData.Hexagon.Block011.half0210Geometry, half0210, half0210Plan⟩,
  ⟨GramData.Hexagon.Block011.half0211, GramData.Hexagon.Block011.half0211Geometry, half0211, half0211Plan⟩,
  ⟨GramData.Hexagon.Block011.half0212, GramData.Hexagon.Block011.half0212Geometry, half0212, half0212Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0194_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0194, GramData.Hexagon.Block011.half0194Geometry, half0194, half0194Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0194_check : check GramData.Hexagon.Block011.half0194 GramData.Hexagon.Block011.half0194Geometry half0194 = true :=
  (Bool.and_eq_true_iff.mp half0194_checked).1
theorem half0194_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0194.rows
    GramData.Hexagon.Block011.half0194Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0194Plan = true :=
  (Bool.and_eq_true_iff.mp half0194_checked).2

private theorem half0195_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0195, GramData.Hexagon.Block011.half0195Geometry, half0195, half0195Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0195_check : check GramData.Hexagon.Block011.half0195 GramData.Hexagon.Block011.half0195Geometry half0195 = true :=
  (Bool.and_eq_true_iff.mp half0195_checked).1
theorem half0195_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0195.rows
    GramData.Hexagon.Block011.half0195Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0195Plan = true :=
  (Bool.and_eq_true_iff.mp half0195_checked).2

private theorem half0196_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0196, GramData.Hexagon.Block011.half0196Geometry, half0196, half0196Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0196_check : check GramData.Hexagon.Block011.half0196 GramData.Hexagon.Block011.half0196Geometry half0196 = true :=
  (Bool.and_eq_true_iff.mp half0196_checked).1
theorem half0196_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0196.rows
    GramData.Hexagon.Block011.half0196Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0196Plan = true :=
  (Bool.and_eq_true_iff.mp half0196_checked).2

private theorem half0197_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0197, GramData.Hexagon.Block011.half0197Geometry, half0197, half0197Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0197_check : check GramData.Hexagon.Block011.half0197 GramData.Hexagon.Block011.half0197Geometry half0197 = true :=
  (Bool.and_eq_true_iff.mp half0197_checked).1
theorem half0197_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0197.rows
    GramData.Hexagon.Block011.half0197Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0197Plan = true :=
  (Bool.and_eq_true_iff.mp half0197_checked).2

private theorem half0198_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0198, GramData.Hexagon.Block011.half0198Geometry, half0198, half0198Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0198_check : check GramData.Hexagon.Block011.half0198 GramData.Hexagon.Block011.half0198Geometry half0198 = true :=
  (Bool.and_eq_true_iff.mp half0198_checked).1
theorem half0198_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0198.rows
    GramData.Hexagon.Block011.half0198Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0198Plan = true :=
  (Bool.and_eq_true_iff.mp half0198_checked).2

private theorem half0199_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0199, GramData.Hexagon.Block011.half0199Geometry, half0199, half0199Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0199_check : check GramData.Hexagon.Block011.half0199 GramData.Hexagon.Block011.half0199Geometry half0199 = true :=
  (Bool.and_eq_true_iff.mp half0199_checked).1
theorem half0199_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0199.rows
    GramData.Hexagon.Block011.half0199Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0199Plan = true :=
  (Bool.and_eq_true_iff.mp half0199_checked).2

private theorem half0200_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0200, GramData.Hexagon.Block011.half0200Geometry, half0200, half0200Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0200_check : check GramData.Hexagon.Block011.half0200 GramData.Hexagon.Block011.half0200Geometry half0200 = true :=
  (Bool.and_eq_true_iff.mp half0200_checked).1
theorem half0200_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0200.rows
    GramData.Hexagon.Block011.half0200Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0200Plan = true :=
  (Bool.and_eq_true_iff.mp half0200_checked).2

private theorem half0201_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0201, GramData.Hexagon.Block011.half0201Geometry, half0201, half0201Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0201_check : check GramData.Hexagon.Block011.half0201 GramData.Hexagon.Block011.half0201Geometry half0201 = true :=
  (Bool.and_eq_true_iff.mp half0201_checked).1
theorem half0201_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0201.rows
    GramData.Hexagon.Block011.half0201Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0201Plan = true :=
  (Bool.and_eq_true_iff.mp half0201_checked).2

private theorem half0202_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0202, GramData.Hexagon.Block011.half0202Geometry, half0202, half0202Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0202_check : check GramData.Hexagon.Block011.half0202 GramData.Hexagon.Block011.half0202Geometry half0202 = true :=
  (Bool.and_eq_true_iff.mp half0202_checked).1
theorem half0202_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0202.rows
    GramData.Hexagon.Block011.half0202Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0202Plan = true :=
  (Bool.and_eq_true_iff.mp half0202_checked).2

private theorem half0203_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0203, GramData.Hexagon.Block011.half0203Geometry, half0203, half0203Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0203_check : check GramData.Hexagon.Block011.half0203 GramData.Hexagon.Block011.half0203Geometry half0203 = true :=
  (Bool.and_eq_true_iff.mp half0203_checked).1
theorem half0203_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0203.rows
    GramData.Hexagon.Block011.half0203Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0203Plan = true :=
  (Bool.and_eq_true_iff.mp half0203_checked).2

private theorem half0204_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0204, GramData.Hexagon.Block011.half0204Geometry, half0204, half0204Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0204_check : check GramData.Hexagon.Block011.half0204 GramData.Hexagon.Block011.half0204Geometry half0204 = true :=
  (Bool.and_eq_true_iff.mp half0204_checked).1
theorem half0204_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0204.rows
    GramData.Hexagon.Block011.half0204Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0204Plan = true :=
  (Bool.and_eq_true_iff.mp half0204_checked).2

private theorem half0205_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0205, GramData.Hexagon.Block011.half0205Geometry, half0205, half0205Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0205_check : check GramData.Hexagon.Block011.half0205 GramData.Hexagon.Block011.half0205Geometry half0205 = true :=
  (Bool.and_eq_true_iff.mp half0205_checked).1
theorem half0205_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0205.rows
    GramData.Hexagon.Block011.half0205Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0205Plan = true :=
  (Bool.and_eq_true_iff.mp half0205_checked).2

private theorem half0206_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0206, GramData.Hexagon.Block011.half0206Geometry, half0206, half0206Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0206_check : check GramData.Hexagon.Block011.half0206 GramData.Hexagon.Block011.half0206Geometry half0206 = true :=
  (Bool.and_eq_true_iff.mp half0206_checked).1
theorem half0206_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0206.rows
    GramData.Hexagon.Block011.half0206Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0206Plan = true :=
  (Bool.and_eq_true_iff.mp half0206_checked).2

private theorem half0210_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0210, GramData.Hexagon.Block011.half0210Geometry, half0210, half0210Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0210_check : check GramData.Hexagon.Block011.half0210 GramData.Hexagon.Block011.half0210Geometry half0210 = true :=
  (Bool.and_eq_true_iff.mp half0210_checked).1
theorem half0210_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0210.rows
    GramData.Hexagon.Block011.half0210Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0210Plan = true :=
  (Bool.and_eq_true_iff.mp half0210_checked).2

private theorem half0211_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0211, GramData.Hexagon.Block011.half0211Geometry, half0211, half0211Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0211_check : check GramData.Hexagon.Block011.half0211 GramData.Hexagon.Block011.half0211Geometry half0211 = true :=
  (Bool.and_eq_true_iff.mp half0211_checked).1
theorem half0211_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0211.rows
    GramData.Hexagon.Block011.half0211Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0211Plan = true :=
  (Bool.and_eq_true_iff.mp half0211_checked).2

private theorem half0212_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block011.half0212, GramData.Hexagon.Block011.half0212Geometry, half0212, half0212Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0212_check : check GramData.Hexagon.Block011.half0212 GramData.Hexagon.Block011.half0212Geometry half0212 = true :=
  (Bool.and_eq_true_iff.mp half0212_checked).1
theorem half0212_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block011.half0212.rows
    GramData.Hexagon.Block011.half0212Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0212Plan = true :=
  (Bool.and_eq_true_iff.mp half0212_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block011
