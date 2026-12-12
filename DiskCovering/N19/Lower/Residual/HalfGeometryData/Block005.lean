module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block005
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block005
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block005
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15M:ZcGLI5-1Fh4K]br_aGD:g#uXl%19Q5%,+3-w.&Pz#0ti0mE6OFvk:E#ZcAWqQBw+Rsb[,62?rz@z(,5D@xLz9dl#O&^dhsbyx!YS8F@Z4Pb3ZJ8&&DN@I-TivpQ6=~(*SO6+e02Mm]JnJ/-5dvJfpdgT-RQZMByI3cOdD[Qyx#;qS-kR+.R[d+JI2E0~K(+uf0-DKJ5ETQW3Z8)kgb,o;BMy)v4!Sh=R0LtqNSsff7&#dl3C0LBR3L2#0,$sN+vzJ_VE7qw0IBplO+kt:O/6DuPev1;0Z^^?i2-gmZJfXggk=Wq6r(k8*^2oMu.iT[.+yV+KdET.U2Gk7-foo0P**ce0gwQk&0Han9S]]L7^4LAhETv-d]YnK1SXC"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0089 : Certificate := decoded.getD 0 defaultCertificate
def half0089Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0090 : Certificate := decoded.getD 1 defaultCertificate
def half0090Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0091 : Certificate := decoded.getD 2 defaultCertificate
def half0091Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0092 : Certificate := decoded.getD 3 defaultCertificate
def half0092Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0093 : Certificate := decoded.getD 4 defaultCertificate
def half0093Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0094 : Certificate := decoded.getD 5 defaultCertificate
def half0094Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0095 : Certificate := decoded.getD 6 defaultCertificate
def half0095Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0096 : Certificate := decoded.getD 7 defaultCertificate
def half0096Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0097 : Certificate := decoded.getD 8 defaultCertificate
def half0097Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0098 : Certificate := decoded.getD 9 defaultCertificate
def half0098Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0099 : Certificate := decoded.getD 10 defaultCertificate
def half0099Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0100 : Certificate := decoded.getD 11 defaultCertificate
def half0100Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0101 : Certificate := decoded.getD 12 defaultCertificate
def half0101Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0102 : Certificate := decoded.getD 13 defaultCertificate
def half0102Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0103 : Certificate := decoded.getD 14 defaultCertificate
def half0103Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0104 : Certificate := decoded.getD 15 defaultCertificate
def half0104Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block005.half0089, GramData.Hexagon.Block005.half0089Geometry, half0089, half0089Plan⟩,
  ⟨GramData.Hexagon.Block005.half0090, GramData.Hexagon.Block005.half0090Geometry, half0090, half0090Plan⟩,
  ⟨GramData.Hexagon.Block005.half0091, GramData.Hexagon.Block005.half0091Geometry, half0091, half0091Plan⟩,
  ⟨GramData.Hexagon.Block005.half0092, GramData.Hexagon.Block005.half0092Geometry, half0092, half0092Plan⟩,
  ⟨GramData.Hexagon.Block005.half0093, GramData.Hexagon.Block005.half0093Geometry, half0093, half0093Plan⟩,
  ⟨GramData.Hexagon.Block005.half0094, GramData.Hexagon.Block005.half0094Geometry, half0094, half0094Plan⟩,
  ⟨GramData.Hexagon.Block005.half0095, GramData.Hexagon.Block005.half0095Geometry, half0095, half0095Plan⟩,
  ⟨GramData.Hexagon.Block005.half0096, GramData.Hexagon.Block005.half0096Geometry, half0096, half0096Plan⟩,
  ⟨GramData.Hexagon.Block005.half0097, GramData.Hexagon.Block005.half0097Geometry, half0097, half0097Plan⟩,
  ⟨GramData.Hexagon.Block005.half0098, GramData.Hexagon.Block005.half0098Geometry, half0098, half0098Plan⟩,
  ⟨GramData.Hexagon.Block005.half0099, GramData.Hexagon.Block005.half0099Geometry, half0099, half0099Plan⟩,
  ⟨GramData.Hexagon.Block005.half0100, GramData.Hexagon.Block005.half0100Geometry, half0100, half0100Plan⟩,
  ⟨GramData.Hexagon.Block005.half0101, GramData.Hexagon.Block005.half0101Geometry, half0101, half0101Plan⟩,
  ⟨GramData.Hexagon.Block005.half0102, GramData.Hexagon.Block005.half0102Geometry, half0102, half0102Plan⟩,
  ⟨GramData.Hexagon.Block005.half0103, GramData.Hexagon.Block005.half0103Geometry, half0103, half0103Plan⟩,
  ⟨GramData.Hexagon.Block005.half0104, GramData.Hexagon.Block005.half0104Geometry, half0104, half0104Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0089_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0089, GramData.Hexagon.Block005.half0089Geometry, half0089, half0089Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0089_check : check GramData.Hexagon.Block005.half0089 GramData.Hexagon.Block005.half0089Geometry half0089 = true :=
  (Bool.and_eq_true_iff.mp half0089_checked).1
theorem half0089_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0089.rows
    GramData.Hexagon.Block005.half0089Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0089Plan = true :=
  (Bool.and_eq_true_iff.mp half0089_checked).2

private theorem half0090_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0090, GramData.Hexagon.Block005.half0090Geometry, half0090, half0090Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0090_check : check GramData.Hexagon.Block005.half0090 GramData.Hexagon.Block005.half0090Geometry half0090 = true :=
  (Bool.and_eq_true_iff.mp half0090_checked).1
theorem half0090_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0090.rows
    GramData.Hexagon.Block005.half0090Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0090Plan = true :=
  (Bool.and_eq_true_iff.mp half0090_checked).2

private theorem half0091_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0091, GramData.Hexagon.Block005.half0091Geometry, half0091, half0091Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0091_check : check GramData.Hexagon.Block005.half0091 GramData.Hexagon.Block005.half0091Geometry half0091 = true :=
  (Bool.and_eq_true_iff.mp half0091_checked).1
theorem half0091_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0091.rows
    GramData.Hexagon.Block005.half0091Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0091Plan = true :=
  (Bool.and_eq_true_iff.mp half0091_checked).2

private theorem half0092_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0092, GramData.Hexagon.Block005.half0092Geometry, half0092, half0092Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0092_check : check GramData.Hexagon.Block005.half0092 GramData.Hexagon.Block005.half0092Geometry half0092 = true :=
  (Bool.and_eq_true_iff.mp half0092_checked).1
theorem half0092_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0092.rows
    GramData.Hexagon.Block005.half0092Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0092Plan = true :=
  (Bool.and_eq_true_iff.mp half0092_checked).2

private theorem half0093_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0093, GramData.Hexagon.Block005.half0093Geometry, half0093, half0093Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0093_check : check GramData.Hexagon.Block005.half0093 GramData.Hexagon.Block005.half0093Geometry half0093 = true :=
  (Bool.and_eq_true_iff.mp half0093_checked).1
theorem half0093_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0093.rows
    GramData.Hexagon.Block005.half0093Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0093Plan = true :=
  (Bool.and_eq_true_iff.mp half0093_checked).2

private theorem half0094_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0094, GramData.Hexagon.Block005.half0094Geometry, half0094, half0094Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0094_check : check GramData.Hexagon.Block005.half0094 GramData.Hexagon.Block005.half0094Geometry half0094 = true :=
  (Bool.and_eq_true_iff.mp half0094_checked).1
theorem half0094_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0094.rows
    GramData.Hexagon.Block005.half0094Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0094Plan = true :=
  (Bool.and_eq_true_iff.mp half0094_checked).2

private theorem half0095_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0095, GramData.Hexagon.Block005.half0095Geometry, half0095, half0095Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0095_check : check GramData.Hexagon.Block005.half0095 GramData.Hexagon.Block005.half0095Geometry half0095 = true :=
  (Bool.and_eq_true_iff.mp half0095_checked).1
theorem half0095_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0095.rows
    GramData.Hexagon.Block005.half0095Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0095Plan = true :=
  (Bool.and_eq_true_iff.mp half0095_checked).2

private theorem half0096_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0096, GramData.Hexagon.Block005.half0096Geometry, half0096, half0096Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0096_check : check GramData.Hexagon.Block005.half0096 GramData.Hexagon.Block005.half0096Geometry half0096 = true :=
  (Bool.and_eq_true_iff.mp half0096_checked).1
theorem half0096_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0096.rows
    GramData.Hexagon.Block005.half0096Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0096Plan = true :=
  (Bool.and_eq_true_iff.mp half0096_checked).2

private theorem half0097_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0097, GramData.Hexagon.Block005.half0097Geometry, half0097, half0097Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0097_check : check GramData.Hexagon.Block005.half0097 GramData.Hexagon.Block005.half0097Geometry half0097 = true :=
  (Bool.and_eq_true_iff.mp half0097_checked).1
theorem half0097_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0097.rows
    GramData.Hexagon.Block005.half0097Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0097Plan = true :=
  (Bool.and_eq_true_iff.mp half0097_checked).2

private theorem half0098_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0098, GramData.Hexagon.Block005.half0098Geometry, half0098, half0098Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0098_check : check GramData.Hexagon.Block005.half0098 GramData.Hexagon.Block005.half0098Geometry half0098 = true :=
  (Bool.and_eq_true_iff.mp half0098_checked).1
theorem half0098_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0098.rows
    GramData.Hexagon.Block005.half0098Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0098Plan = true :=
  (Bool.and_eq_true_iff.mp half0098_checked).2

private theorem half0099_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0099, GramData.Hexagon.Block005.half0099Geometry, half0099, half0099Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0099_check : check GramData.Hexagon.Block005.half0099 GramData.Hexagon.Block005.half0099Geometry half0099 = true :=
  (Bool.and_eq_true_iff.mp half0099_checked).1
theorem half0099_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0099.rows
    GramData.Hexagon.Block005.half0099Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0099Plan = true :=
  (Bool.and_eq_true_iff.mp half0099_checked).2

private theorem half0100_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0100, GramData.Hexagon.Block005.half0100Geometry, half0100, half0100Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0100_check : check GramData.Hexagon.Block005.half0100 GramData.Hexagon.Block005.half0100Geometry half0100 = true :=
  (Bool.and_eq_true_iff.mp half0100_checked).1
theorem half0100_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0100.rows
    GramData.Hexagon.Block005.half0100Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0100Plan = true :=
  (Bool.and_eq_true_iff.mp half0100_checked).2

private theorem half0101_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0101, GramData.Hexagon.Block005.half0101Geometry, half0101, half0101Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0101_check : check GramData.Hexagon.Block005.half0101 GramData.Hexagon.Block005.half0101Geometry half0101 = true :=
  (Bool.and_eq_true_iff.mp half0101_checked).1
theorem half0101_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0101.rows
    GramData.Hexagon.Block005.half0101Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0101Plan = true :=
  (Bool.and_eq_true_iff.mp half0101_checked).2

private theorem half0102_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0102, GramData.Hexagon.Block005.half0102Geometry, half0102, half0102Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0102_check : check GramData.Hexagon.Block005.half0102 GramData.Hexagon.Block005.half0102Geometry half0102 = true :=
  (Bool.and_eq_true_iff.mp half0102_checked).1
theorem half0102_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0102.rows
    GramData.Hexagon.Block005.half0102Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0102Plan = true :=
  (Bool.and_eq_true_iff.mp half0102_checked).2

private theorem half0103_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0103, GramData.Hexagon.Block005.half0103Geometry, half0103, half0103Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0103_check : check GramData.Hexagon.Block005.half0103 GramData.Hexagon.Block005.half0103Geometry half0103 = true :=
  (Bool.and_eq_true_iff.mp half0103_checked).1
theorem half0103_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0103.rows
    GramData.Hexagon.Block005.half0103Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0103Plan = true :=
  (Bool.and_eq_true_iff.mp half0103_checked).2

private theorem half0104_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block005.half0104, GramData.Hexagon.Block005.half0104Geometry, half0104, half0104Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0104_check : check GramData.Hexagon.Block005.half0104 GramData.Hexagon.Block005.half0104Geometry half0104 = true :=
  (Bool.and_eq_true_iff.mp half0104_checked).1
theorem half0104_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block005.half0104.rows
    GramData.Hexagon.Block005.half0104Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0104Plan = true :=
  (Bool.and_eq_true_iff.mp half0104_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block005
