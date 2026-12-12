module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block015
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block015
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block015
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UB=3RyH3VLI5*0*grr8x]QO8m75@nte@2*dW8SEo5uhFL_f#f/zA+RrH=Z:9(hy:1($s(%egctuXKfGgMn-i$Y3I6n-~!jU-yQnfT$g,fK3GOwC$CaAPSG7o?@h*L@mgI026#D=Z..=gSvde)z=nUjUl~f@,)-LmAwlth61N/05T906e1u_1F,:8;.o)!1!a1@quS3*Y[Vw,ftKxPDPIyOh~e3SgT9SE)j&oaFwTi*Qve_s,Li[*iVEjj05Sj*z9dl+1F,:8q?S=U-bqHjqtNYx1Q?%;r/706i/LJ;M1X=H1Q=?t82~CIoKLj[axyYVfP);^7]CQY04gK^5Mcrd3ITHFVmk+UZY$O/%b4hMfdr5X01"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0261 : Certificate := decoded.getD 0 defaultCertificate
def half0261Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0262 : Certificate := decoded.getD 1 defaultCertificate
def half0262Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0263 : Certificate := decoded.getD 2 defaultCertificate
def half0263Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0264 : Certificate := decoded.getD 3 defaultCertificate
def half0264Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0265 : Certificate := decoded.getD 4 defaultCertificate
def half0265Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0266 : Certificate := decoded.getD 5 defaultCertificate
def half0266Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0267 : Certificate := decoded.getD 6 defaultCertificate
def half0267Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0268 : Certificate := decoded.getD 7 defaultCertificate
def half0268Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0269 : Certificate := decoded.getD 8 defaultCertificate
def half0269Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0270 : Certificate := decoded.getD 9 defaultCertificate
def half0270Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0271 : Certificate := decoded.getD 10 defaultCertificate
def half0271Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0272 : Certificate := decoded.getD 11 defaultCertificate
def half0272Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0273 : Certificate := decoded.getD 12 defaultCertificate
def half0273Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0274 : Certificate := decoded.getD 13 defaultCertificate
def half0274Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0275 : Certificate := decoded.getD 14 defaultCertificate
def half0275Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0276 : Certificate := decoded.getD 15 defaultCertificate
def half0276Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block015.half0261, GramData.Hexagon.Block015.half0261Geometry, half0261, half0261Plan⟩,
  ⟨GramData.Hexagon.Block015.half0262, GramData.Hexagon.Block015.half0262Geometry, half0262, half0262Plan⟩,
  ⟨GramData.Hexagon.Block015.half0263, GramData.Hexagon.Block015.half0263Geometry, half0263, half0263Plan⟩,
  ⟨GramData.Hexagon.Block015.half0264, GramData.Hexagon.Block015.half0264Geometry, half0264, half0264Plan⟩,
  ⟨GramData.Hexagon.Block015.half0265, GramData.Hexagon.Block015.half0265Geometry, half0265, half0265Plan⟩,
  ⟨GramData.Hexagon.Block015.half0266, GramData.Hexagon.Block015.half0266Geometry, half0266, half0266Plan⟩,
  ⟨GramData.Hexagon.Block015.half0267, GramData.Hexagon.Block015.half0267Geometry, half0267, half0267Plan⟩,
  ⟨GramData.Hexagon.Block015.half0268, GramData.Hexagon.Block015.half0268Geometry, half0268, half0268Plan⟩,
  ⟨GramData.Hexagon.Block015.half0269, GramData.Hexagon.Block015.half0269Geometry, half0269, half0269Plan⟩,
  ⟨GramData.Hexagon.Block015.half0270, GramData.Hexagon.Block015.half0270Geometry, half0270, half0270Plan⟩,
  ⟨GramData.Hexagon.Block015.half0271, GramData.Hexagon.Block015.half0271Geometry, half0271, half0271Plan⟩,
  ⟨GramData.Hexagon.Block015.half0272, GramData.Hexagon.Block015.half0272Geometry, half0272, half0272Plan⟩,
  ⟨GramData.Hexagon.Block015.half0273, GramData.Hexagon.Block015.half0273Geometry, half0273, half0273Plan⟩,
  ⟨GramData.Hexagon.Block015.half0274, GramData.Hexagon.Block015.half0274Geometry, half0274, half0274Plan⟩,
  ⟨GramData.Hexagon.Block015.half0275, GramData.Hexagon.Block015.half0275Geometry, half0275, half0275Plan⟩,
  ⟨GramData.Hexagon.Block015.half0276, GramData.Hexagon.Block015.half0276Geometry, half0276, half0276Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0261_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0261, GramData.Hexagon.Block015.half0261Geometry, half0261, half0261Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0261_check : check GramData.Hexagon.Block015.half0261 GramData.Hexagon.Block015.half0261Geometry half0261 = true :=
  (Bool.and_eq_true_iff.mp half0261_checked).1
theorem half0261_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0261.rows
    GramData.Hexagon.Block015.half0261Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0261Plan = true :=
  (Bool.and_eq_true_iff.mp half0261_checked).2

private theorem half0262_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0262, GramData.Hexagon.Block015.half0262Geometry, half0262, half0262Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0262_check : check GramData.Hexagon.Block015.half0262 GramData.Hexagon.Block015.half0262Geometry half0262 = true :=
  (Bool.and_eq_true_iff.mp half0262_checked).1
theorem half0262_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0262.rows
    GramData.Hexagon.Block015.half0262Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0262Plan = true :=
  (Bool.and_eq_true_iff.mp half0262_checked).2

private theorem half0263_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0263, GramData.Hexagon.Block015.half0263Geometry, half0263, half0263Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0263_check : check GramData.Hexagon.Block015.half0263 GramData.Hexagon.Block015.half0263Geometry half0263 = true :=
  (Bool.and_eq_true_iff.mp half0263_checked).1
theorem half0263_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0263.rows
    GramData.Hexagon.Block015.half0263Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0263Plan = true :=
  (Bool.and_eq_true_iff.mp half0263_checked).2

private theorem half0264_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0264, GramData.Hexagon.Block015.half0264Geometry, half0264, half0264Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0264_check : check GramData.Hexagon.Block015.half0264 GramData.Hexagon.Block015.half0264Geometry half0264 = true :=
  (Bool.and_eq_true_iff.mp half0264_checked).1
theorem half0264_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0264.rows
    GramData.Hexagon.Block015.half0264Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0264Plan = true :=
  (Bool.and_eq_true_iff.mp half0264_checked).2

private theorem half0265_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0265, GramData.Hexagon.Block015.half0265Geometry, half0265, half0265Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0265_check : check GramData.Hexagon.Block015.half0265 GramData.Hexagon.Block015.half0265Geometry half0265 = true :=
  (Bool.and_eq_true_iff.mp half0265_checked).1
theorem half0265_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0265.rows
    GramData.Hexagon.Block015.half0265Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0265Plan = true :=
  (Bool.and_eq_true_iff.mp half0265_checked).2

private theorem half0266_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0266, GramData.Hexagon.Block015.half0266Geometry, half0266, half0266Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0266_check : check GramData.Hexagon.Block015.half0266 GramData.Hexagon.Block015.half0266Geometry half0266 = true :=
  (Bool.and_eq_true_iff.mp half0266_checked).1
theorem half0266_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0266.rows
    GramData.Hexagon.Block015.half0266Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0266Plan = true :=
  (Bool.and_eq_true_iff.mp half0266_checked).2

private theorem half0267_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0267, GramData.Hexagon.Block015.half0267Geometry, half0267, half0267Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0267_check : check GramData.Hexagon.Block015.half0267 GramData.Hexagon.Block015.half0267Geometry half0267 = true :=
  (Bool.and_eq_true_iff.mp half0267_checked).1
theorem half0267_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0267.rows
    GramData.Hexagon.Block015.half0267Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0267Plan = true :=
  (Bool.and_eq_true_iff.mp half0267_checked).2

private theorem half0268_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0268, GramData.Hexagon.Block015.half0268Geometry, half0268, half0268Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0268_check : check GramData.Hexagon.Block015.half0268 GramData.Hexagon.Block015.half0268Geometry half0268 = true :=
  (Bool.and_eq_true_iff.mp half0268_checked).1
theorem half0268_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0268.rows
    GramData.Hexagon.Block015.half0268Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0268Plan = true :=
  (Bool.and_eq_true_iff.mp half0268_checked).2

private theorem half0269_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0269, GramData.Hexagon.Block015.half0269Geometry, half0269, half0269Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0269_check : check GramData.Hexagon.Block015.half0269 GramData.Hexagon.Block015.half0269Geometry half0269 = true :=
  (Bool.and_eq_true_iff.mp half0269_checked).1
theorem half0269_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0269.rows
    GramData.Hexagon.Block015.half0269Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0269Plan = true :=
  (Bool.and_eq_true_iff.mp half0269_checked).2

private theorem half0270_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0270, GramData.Hexagon.Block015.half0270Geometry, half0270, half0270Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0270_check : check GramData.Hexagon.Block015.half0270 GramData.Hexagon.Block015.half0270Geometry half0270 = true :=
  (Bool.and_eq_true_iff.mp half0270_checked).1
theorem half0270_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0270.rows
    GramData.Hexagon.Block015.half0270Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0270Plan = true :=
  (Bool.and_eq_true_iff.mp half0270_checked).2

private theorem half0271_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0271, GramData.Hexagon.Block015.half0271Geometry, half0271, half0271Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0271_check : check GramData.Hexagon.Block015.half0271 GramData.Hexagon.Block015.half0271Geometry half0271 = true :=
  (Bool.and_eq_true_iff.mp half0271_checked).1
theorem half0271_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0271.rows
    GramData.Hexagon.Block015.half0271Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0271Plan = true :=
  (Bool.and_eq_true_iff.mp half0271_checked).2

private theorem half0272_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0272, GramData.Hexagon.Block015.half0272Geometry, half0272, half0272Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0272_check : check GramData.Hexagon.Block015.half0272 GramData.Hexagon.Block015.half0272Geometry half0272 = true :=
  (Bool.and_eq_true_iff.mp half0272_checked).1
theorem half0272_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0272.rows
    GramData.Hexagon.Block015.half0272Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0272Plan = true :=
  (Bool.and_eq_true_iff.mp half0272_checked).2

private theorem half0273_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0273, GramData.Hexagon.Block015.half0273Geometry, half0273, half0273Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0273_check : check GramData.Hexagon.Block015.half0273 GramData.Hexagon.Block015.half0273Geometry half0273 = true :=
  (Bool.and_eq_true_iff.mp half0273_checked).1
theorem half0273_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0273.rows
    GramData.Hexagon.Block015.half0273Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0273Plan = true :=
  (Bool.and_eq_true_iff.mp half0273_checked).2

private theorem half0274_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0274, GramData.Hexagon.Block015.half0274Geometry, half0274, half0274Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0274_check : check GramData.Hexagon.Block015.half0274 GramData.Hexagon.Block015.half0274Geometry half0274 = true :=
  (Bool.and_eq_true_iff.mp half0274_checked).1
theorem half0274_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0274.rows
    GramData.Hexagon.Block015.half0274Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0274Plan = true :=
  (Bool.and_eq_true_iff.mp half0274_checked).2

private theorem half0275_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0275, GramData.Hexagon.Block015.half0275Geometry, half0275, half0275Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0275_check : check GramData.Hexagon.Block015.half0275 GramData.Hexagon.Block015.half0275Geometry half0275 = true :=
  (Bool.and_eq_true_iff.mp half0275_checked).1
theorem half0275_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0275.rows
    GramData.Hexagon.Block015.half0275Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0275Plan = true :=
  (Bool.and_eq_true_iff.mp half0275_checked).2

private theorem half0276_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block015.half0276, GramData.Hexagon.Block015.half0276Geometry, half0276, half0276Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0276_check : check GramData.Hexagon.Block015.half0276 GramData.Hexagon.Block015.half0276Geometry half0276 = true :=
  (Bool.and_eq_true_iff.mp half0276_checked).1
theorem half0276_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block015.half0276.rows
    GramData.Hexagon.Block015.half0276Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0276Plan = true :=
  (Bool.and_eq_true_iff.mp half0276_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block015
