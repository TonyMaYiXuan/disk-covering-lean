module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block017
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block017
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block017
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15Ry7^ULI5*Gm:)0(w[)UX@:n^(b-pw[hCY?~0]?h_=_*0FcMlH9*w06ejMNSrWef$e#W4N&,62?r-9F?H2nd-A*m_boLr4HbRIiB;0,$t2S7IDsm8SUgXZaa+FcmqwVz$7n099,SO^RBeBGl5!FhxJ$AtWvx2s_Gv13cil4Z+uK%7zzUz=;l31mXZ[R]#uxRR4gB0,$t2]G#h38Cn=jP-D*ka*zV6m2PFWjMc&s-nM@CcLDMl)T=Dq$~0$.Y#pz]iy3)c4Kq#QkU*S3Tp?GF5EUrR$bhIFRT9hYiDmajs;,_wV1gt7=Z]$QYG5F)iGYH&V1hUb46dN.YG5F)iGYH&1_&"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0296 : Certificate := decoded.getD 0 defaultCertificate
def half0296Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0297 : Certificate := decoded.getD 1 defaultCertificate
def half0297Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0298 : Certificate := decoded.getD 2 defaultCertificate
def half0298Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0299 : Certificate := decoded.getD 3 defaultCertificate
def half0299Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0300 : Certificate := decoded.getD 4 defaultCertificate
def half0300Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0301 : Certificate := decoded.getD 5 defaultCertificate
def half0301Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0302 : Certificate := decoded.getD 6 defaultCertificate
def half0302Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0303 : Certificate := decoded.getD 7 defaultCertificate
def half0303Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0304 : Certificate := decoded.getD 8 defaultCertificate
def half0304Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0305 : Certificate := decoded.getD 9 defaultCertificate
def half0305Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0306 : Certificate := decoded.getD 10 defaultCertificate
def half0306Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0307 : Certificate := decoded.getD 11 defaultCertificate
def half0307Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0308 : Certificate := decoded.getD 12 defaultCertificate
def half0308Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0309 : Certificate := decoded.getD 13 defaultCertificate
def half0309Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0310 : Certificate := decoded.getD 14 defaultCertificate
def half0310Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0311 : Certificate := decoded.getD 15 defaultCertificate
def half0311Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block017.half0296, GramData.Hexagon.Block017.half0296Geometry, half0296, half0296Plan⟩,
  ⟨GramData.Hexagon.Block017.half0297, GramData.Hexagon.Block017.half0297Geometry, half0297, half0297Plan⟩,
  ⟨GramData.Hexagon.Block017.half0298, GramData.Hexagon.Block017.half0298Geometry, half0298, half0298Plan⟩,
  ⟨GramData.Hexagon.Block017.half0299, GramData.Hexagon.Block017.half0299Geometry, half0299, half0299Plan⟩,
  ⟨GramData.Hexagon.Block017.half0300, GramData.Hexagon.Block017.half0300Geometry, half0300, half0300Plan⟩,
  ⟨GramData.Hexagon.Block017.half0301, GramData.Hexagon.Block017.half0301Geometry, half0301, half0301Plan⟩,
  ⟨GramData.Hexagon.Block017.half0302, GramData.Hexagon.Block017.half0302Geometry, half0302, half0302Plan⟩,
  ⟨GramData.Hexagon.Block017.half0303, GramData.Hexagon.Block017.half0303Geometry, half0303, half0303Plan⟩,
  ⟨GramData.Hexagon.Block017.half0304, GramData.Hexagon.Block017.half0304Geometry, half0304, half0304Plan⟩,
  ⟨GramData.Hexagon.Block017.half0305, GramData.Hexagon.Block017.half0305Geometry, half0305, half0305Plan⟩,
  ⟨GramData.Hexagon.Block017.half0306, GramData.Hexagon.Block017.half0306Geometry, half0306, half0306Plan⟩,
  ⟨GramData.Hexagon.Block017.half0307, GramData.Hexagon.Block017.half0307Geometry, half0307, half0307Plan⟩,
  ⟨GramData.Hexagon.Block017.half0308, GramData.Hexagon.Block017.half0308Geometry, half0308, half0308Plan⟩,
  ⟨GramData.Hexagon.Block017.half0309, GramData.Hexagon.Block017.half0309Geometry, half0309, half0309Plan⟩,
  ⟨GramData.Hexagon.Block017.half0310, GramData.Hexagon.Block017.half0310Geometry, half0310, half0310Plan⟩,
  ⟨GramData.Hexagon.Block017.half0311, GramData.Hexagon.Block017.half0311Geometry, half0311, half0311Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0296_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0296, GramData.Hexagon.Block017.half0296Geometry, half0296, half0296Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0296_check : check GramData.Hexagon.Block017.half0296 GramData.Hexagon.Block017.half0296Geometry half0296 = true :=
  (Bool.and_eq_true_iff.mp half0296_checked).1
theorem half0296_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0296.rows
    GramData.Hexagon.Block017.half0296Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0296Plan = true :=
  (Bool.and_eq_true_iff.mp half0296_checked).2

private theorem half0297_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0297, GramData.Hexagon.Block017.half0297Geometry, half0297, half0297Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0297_check : check GramData.Hexagon.Block017.half0297 GramData.Hexagon.Block017.half0297Geometry half0297 = true :=
  (Bool.and_eq_true_iff.mp half0297_checked).1
theorem half0297_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0297.rows
    GramData.Hexagon.Block017.half0297Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0297Plan = true :=
  (Bool.and_eq_true_iff.mp half0297_checked).2

private theorem half0298_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0298, GramData.Hexagon.Block017.half0298Geometry, half0298, half0298Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0298_check : check GramData.Hexagon.Block017.half0298 GramData.Hexagon.Block017.half0298Geometry half0298 = true :=
  (Bool.and_eq_true_iff.mp half0298_checked).1
theorem half0298_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0298.rows
    GramData.Hexagon.Block017.half0298Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0298Plan = true :=
  (Bool.and_eq_true_iff.mp half0298_checked).2

private theorem half0299_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0299, GramData.Hexagon.Block017.half0299Geometry, half0299, half0299Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0299_check : check GramData.Hexagon.Block017.half0299 GramData.Hexagon.Block017.half0299Geometry half0299 = true :=
  (Bool.and_eq_true_iff.mp half0299_checked).1
theorem half0299_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0299.rows
    GramData.Hexagon.Block017.half0299Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0299Plan = true :=
  (Bool.and_eq_true_iff.mp half0299_checked).2

private theorem half0300_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0300, GramData.Hexagon.Block017.half0300Geometry, half0300, half0300Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0300_check : check GramData.Hexagon.Block017.half0300 GramData.Hexagon.Block017.half0300Geometry half0300 = true :=
  (Bool.and_eq_true_iff.mp half0300_checked).1
theorem half0300_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0300.rows
    GramData.Hexagon.Block017.half0300Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0300Plan = true :=
  (Bool.and_eq_true_iff.mp half0300_checked).2

private theorem half0301_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0301, GramData.Hexagon.Block017.half0301Geometry, half0301, half0301Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0301_check : check GramData.Hexagon.Block017.half0301 GramData.Hexagon.Block017.half0301Geometry half0301 = true :=
  (Bool.and_eq_true_iff.mp half0301_checked).1
theorem half0301_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0301.rows
    GramData.Hexagon.Block017.half0301Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0301Plan = true :=
  (Bool.and_eq_true_iff.mp half0301_checked).2

private theorem half0302_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0302, GramData.Hexagon.Block017.half0302Geometry, half0302, half0302Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0302_check : check GramData.Hexagon.Block017.half0302 GramData.Hexagon.Block017.half0302Geometry half0302 = true :=
  (Bool.and_eq_true_iff.mp half0302_checked).1
theorem half0302_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0302.rows
    GramData.Hexagon.Block017.half0302Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0302Plan = true :=
  (Bool.and_eq_true_iff.mp half0302_checked).2

private theorem half0303_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0303, GramData.Hexagon.Block017.half0303Geometry, half0303, half0303Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0303_check : check GramData.Hexagon.Block017.half0303 GramData.Hexagon.Block017.half0303Geometry half0303 = true :=
  (Bool.and_eq_true_iff.mp half0303_checked).1
theorem half0303_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0303.rows
    GramData.Hexagon.Block017.half0303Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0303Plan = true :=
  (Bool.and_eq_true_iff.mp half0303_checked).2

private theorem half0304_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0304, GramData.Hexagon.Block017.half0304Geometry, half0304, half0304Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0304_check : check GramData.Hexagon.Block017.half0304 GramData.Hexagon.Block017.half0304Geometry half0304 = true :=
  (Bool.and_eq_true_iff.mp half0304_checked).1
theorem half0304_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0304.rows
    GramData.Hexagon.Block017.half0304Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0304Plan = true :=
  (Bool.and_eq_true_iff.mp half0304_checked).2

private theorem half0305_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0305, GramData.Hexagon.Block017.half0305Geometry, half0305, half0305Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0305_check : check GramData.Hexagon.Block017.half0305 GramData.Hexagon.Block017.half0305Geometry half0305 = true :=
  (Bool.and_eq_true_iff.mp half0305_checked).1
theorem half0305_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0305.rows
    GramData.Hexagon.Block017.half0305Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0305Plan = true :=
  (Bool.and_eq_true_iff.mp half0305_checked).2

private theorem half0306_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0306, GramData.Hexagon.Block017.half0306Geometry, half0306, half0306Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0306_check : check GramData.Hexagon.Block017.half0306 GramData.Hexagon.Block017.half0306Geometry half0306 = true :=
  (Bool.and_eq_true_iff.mp half0306_checked).1
theorem half0306_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0306.rows
    GramData.Hexagon.Block017.half0306Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0306Plan = true :=
  (Bool.and_eq_true_iff.mp half0306_checked).2

private theorem half0307_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0307, GramData.Hexagon.Block017.half0307Geometry, half0307, half0307Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0307_check : check GramData.Hexagon.Block017.half0307 GramData.Hexagon.Block017.half0307Geometry half0307 = true :=
  (Bool.and_eq_true_iff.mp half0307_checked).1
theorem half0307_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0307.rows
    GramData.Hexagon.Block017.half0307Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0307Plan = true :=
  (Bool.and_eq_true_iff.mp half0307_checked).2

private theorem half0308_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0308, GramData.Hexagon.Block017.half0308Geometry, half0308, half0308Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0308_check : check GramData.Hexagon.Block017.half0308 GramData.Hexagon.Block017.half0308Geometry half0308 = true :=
  (Bool.and_eq_true_iff.mp half0308_checked).1
theorem half0308_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0308.rows
    GramData.Hexagon.Block017.half0308Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0308Plan = true :=
  (Bool.and_eq_true_iff.mp half0308_checked).2

private theorem half0309_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0309, GramData.Hexagon.Block017.half0309Geometry, half0309, half0309Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0309_check : check GramData.Hexagon.Block017.half0309 GramData.Hexagon.Block017.half0309Geometry half0309 = true :=
  (Bool.and_eq_true_iff.mp half0309_checked).1
theorem half0309_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0309.rows
    GramData.Hexagon.Block017.half0309Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0309Plan = true :=
  (Bool.and_eq_true_iff.mp half0309_checked).2

private theorem half0310_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0310, GramData.Hexagon.Block017.half0310Geometry, half0310, half0310Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0310_check : check GramData.Hexagon.Block017.half0310 GramData.Hexagon.Block017.half0310Geometry half0310 = true :=
  (Bool.and_eq_true_iff.mp half0310_checked).1
theorem half0310_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0310.rows
    GramData.Hexagon.Block017.half0310Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0310Plan = true :=
  (Bool.and_eq_true_iff.mp half0310_checked).2

private theorem half0311_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block017.half0311, GramData.Hexagon.Block017.half0311Geometry, half0311, half0311Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0311_check : check GramData.Hexagon.Block017.half0311 GramData.Hexagon.Block017.half0311Geometry half0311 = true :=
  (Bool.and_eq_true_iff.mp half0311_checked).1
theorem half0311_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block017.half0311.rows
    GramData.Hexagon.Block017.half0311Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0311Plan = true :=
  (Bool.and_eq_true_iff.mp half0311_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block017
