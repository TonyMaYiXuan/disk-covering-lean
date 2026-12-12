module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block032
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block032
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block032
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy9UK_4Ml~NELI5-0m:)m_xjgGNp%DU](Aj2Cq9,ld3-ldZY4l0_VcHw;/S==uQmu1OlBYNqftM_5%R]yguXKfE2LjmTBiS-[GTC-n6Dv3M^8rSD01x+wL%0.vzp1v~ip5)5$tgQkhVLHCcnukMFcmu=0g!,1H_x~nRlotu-Q:%LEdZJcMQPh3mOvF:x]QO8m75@nhUN&R;5O3k?SY*nTqu)Rq.%wI?rU*t(4Yog6cx@o0Av6s%FU3t191UTG*b]2Aj(Z/SH*wC1QC!0c_yU_8u)TEn##;QTkf;95/#iR2n0q108_6/1O,6c0-[~dHG&9$UgH8R)pWo;DkcI77zpU#kf9L*iW[@B8[I@&U3RcqV.9GOI0ey7;_pvm?0%O5aY0.^2u-8OP&WV,]pB$MfQ+wKReM;K0:P"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0536 : Certificate := decoded.getD 0 defaultCertificate
def half0536Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0537 : Certificate := decoded.getD 1 defaultCertificate
def half0537Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0538 : Certificate := decoded.getD 2 defaultCertificate
def half0538Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0539 : Certificate := decoded.getD 3 defaultCertificate
def half0539Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0540 : Certificate := decoded.getD 4 defaultCertificate
def half0540Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0541 : Certificate := decoded.getD 5 defaultCertificate
def half0541Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0542 : Certificate := decoded.getD 6 defaultCertificate
def half0542Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0543 : Certificate := decoded.getD 7 defaultCertificate
def half0543Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0544 : Certificate := decoded.getD 8 defaultCertificate
def half0544Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0545 : Certificate := decoded.getD 9 defaultCertificate
def half0545Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0546 : Certificate := decoded.getD 10 defaultCertificate
def half0546Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0547 : Certificate := decoded.getD 11 defaultCertificate
def half0547Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0548 : Certificate := decoded.getD 12 defaultCertificate
def half0548Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0549 : Certificate := decoded.getD 13 defaultCertificate
def half0549Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0550 : Certificate := decoded.getD 14 defaultCertificate
def half0550Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0551 : Certificate := decoded.getD 15 defaultCertificate
def half0551Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block032.half0536, GramData.Hexagon.Block032.half0536Geometry, half0536, half0536Plan⟩,
  ⟨GramData.Hexagon.Block032.half0537, GramData.Hexagon.Block032.half0537Geometry, half0537, half0537Plan⟩,
  ⟨GramData.Hexagon.Block032.half0538, GramData.Hexagon.Block032.half0538Geometry, half0538, half0538Plan⟩,
  ⟨GramData.Hexagon.Block032.half0539, GramData.Hexagon.Block032.half0539Geometry, half0539, half0539Plan⟩,
  ⟨GramData.Hexagon.Block032.half0540, GramData.Hexagon.Block032.half0540Geometry, half0540, half0540Plan⟩,
  ⟨GramData.Hexagon.Block032.half0541, GramData.Hexagon.Block032.half0541Geometry, half0541, half0541Plan⟩,
  ⟨GramData.Hexagon.Block032.half0542, GramData.Hexagon.Block032.half0542Geometry, half0542, half0542Plan⟩,
  ⟨GramData.Hexagon.Block032.half0543, GramData.Hexagon.Block032.half0543Geometry, half0543, half0543Plan⟩,
  ⟨GramData.Hexagon.Block032.half0544, GramData.Hexagon.Block032.half0544Geometry, half0544, half0544Plan⟩,
  ⟨GramData.Hexagon.Block032.half0545, GramData.Hexagon.Block032.half0545Geometry, half0545, half0545Plan⟩,
  ⟨GramData.Hexagon.Block032.half0546, GramData.Hexagon.Block032.half0546Geometry, half0546, half0546Plan⟩,
  ⟨GramData.Hexagon.Block032.half0547, GramData.Hexagon.Block032.half0547Geometry, half0547, half0547Plan⟩,
  ⟨GramData.Hexagon.Block032.half0548, GramData.Hexagon.Block032.half0548Geometry, half0548, half0548Plan⟩,
  ⟨GramData.Hexagon.Block032.half0549, GramData.Hexagon.Block032.half0549Geometry, half0549, half0549Plan⟩,
  ⟨GramData.Hexagon.Block032.half0550, GramData.Hexagon.Block032.half0550Geometry, half0550, half0550Plan⟩,
  ⟨GramData.Hexagon.Block032.half0551, GramData.Hexagon.Block032.half0551Geometry, half0551, half0551Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0536_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0536, GramData.Hexagon.Block032.half0536Geometry, half0536, half0536Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0536_check : check GramData.Hexagon.Block032.half0536 GramData.Hexagon.Block032.half0536Geometry half0536 = true :=
  (Bool.and_eq_true_iff.mp half0536_checked).1
theorem half0536_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0536.rows
    GramData.Hexagon.Block032.half0536Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0536Plan = true :=
  (Bool.and_eq_true_iff.mp half0536_checked).2

private theorem half0537_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0537, GramData.Hexagon.Block032.half0537Geometry, half0537, half0537Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0537_check : check GramData.Hexagon.Block032.half0537 GramData.Hexagon.Block032.half0537Geometry half0537 = true :=
  (Bool.and_eq_true_iff.mp half0537_checked).1
theorem half0537_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0537.rows
    GramData.Hexagon.Block032.half0537Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0537Plan = true :=
  (Bool.and_eq_true_iff.mp half0537_checked).2

private theorem half0538_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0538, GramData.Hexagon.Block032.half0538Geometry, half0538, half0538Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0538_check : check GramData.Hexagon.Block032.half0538 GramData.Hexagon.Block032.half0538Geometry half0538 = true :=
  (Bool.and_eq_true_iff.mp half0538_checked).1
theorem half0538_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0538.rows
    GramData.Hexagon.Block032.half0538Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0538Plan = true :=
  (Bool.and_eq_true_iff.mp half0538_checked).2

private theorem half0539_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0539, GramData.Hexagon.Block032.half0539Geometry, half0539, half0539Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0539_check : check GramData.Hexagon.Block032.half0539 GramData.Hexagon.Block032.half0539Geometry half0539 = true :=
  (Bool.and_eq_true_iff.mp half0539_checked).1
theorem half0539_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0539.rows
    GramData.Hexagon.Block032.half0539Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0539Plan = true :=
  (Bool.and_eq_true_iff.mp half0539_checked).2

private theorem half0540_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0540, GramData.Hexagon.Block032.half0540Geometry, half0540, half0540Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0540_check : check GramData.Hexagon.Block032.half0540 GramData.Hexagon.Block032.half0540Geometry half0540 = true :=
  (Bool.and_eq_true_iff.mp half0540_checked).1
theorem half0540_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0540.rows
    GramData.Hexagon.Block032.half0540Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0540Plan = true :=
  (Bool.and_eq_true_iff.mp half0540_checked).2

private theorem half0541_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0541, GramData.Hexagon.Block032.half0541Geometry, half0541, half0541Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0541_check : check GramData.Hexagon.Block032.half0541 GramData.Hexagon.Block032.half0541Geometry half0541 = true :=
  (Bool.and_eq_true_iff.mp half0541_checked).1
theorem half0541_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0541.rows
    GramData.Hexagon.Block032.half0541Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0541Plan = true :=
  (Bool.and_eq_true_iff.mp half0541_checked).2

private theorem half0542_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0542, GramData.Hexagon.Block032.half0542Geometry, half0542, half0542Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0542_check : check GramData.Hexagon.Block032.half0542 GramData.Hexagon.Block032.half0542Geometry half0542 = true :=
  (Bool.and_eq_true_iff.mp half0542_checked).1
theorem half0542_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0542.rows
    GramData.Hexagon.Block032.half0542Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0542Plan = true :=
  (Bool.and_eq_true_iff.mp half0542_checked).2

private theorem half0543_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0543, GramData.Hexagon.Block032.half0543Geometry, half0543, half0543Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0543_check : check GramData.Hexagon.Block032.half0543 GramData.Hexagon.Block032.half0543Geometry half0543 = true :=
  (Bool.and_eq_true_iff.mp half0543_checked).1
theorem half0543_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0543.rows
    GramData.Hexagon.Block032.half0543Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0543Plan = true :=
  (Bool.and_eq_true_iff.mp half0543_checked).2

private theorem half0544_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0544, GramData.Hexagon.Block032.half0544Geometry, half0544, half0544Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0544_check : check GramData.Hexagon.Block032.half0544 GramData.Hexagon.Block032.half0544Geometry half0544 = true :=
  (Bool.and_eq_true_iff.mp half0544_checked).1
theorem half0544_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0544.rows
    GramData.Hexagon.Block032.half0544Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0544Plan = true :=
  (Bool.and_eq_true_iff.mp half0544_checked).2

private theorem half0545_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0545, GramData.Hexagon.Block032.half0545Geometry, half0545, half0545Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0545_check : check GramData.Hexagon.Block032.half0545 GramData.Hexagon.Block032.half0545Geometry half0545 = true :=
  (Bool.and_eq_true_iff.mp half0545_checked).1
theorem half0545_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0545.rows
    GramData.Hexagon.Block032.half0545Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0545Plan = true :=
  (Bool.and_eq_true_iff.mp half0545_checked).2

private theorem half0546_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0546, GramData.Hexagon.Block032.half0546Geometry, half0546, half0546Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0546_check : check GramData.Hexagon.Block032.half0546 GramData.Hexagon.Block032.half0546Geometry half0546 = true :=
  (Bool.and_eq_true_iff.mp half0546_checked).1
theorem half0546_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0546.rows
    GramData.Hexagon.Block032.half0546Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0546Plan = true :=
  (Bool.and_eq_true_iff.mp half0546_checked).2

private theorem half0547_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0547, GramData.Hexagon.Block032.half0547Geometry, half0547, half0547Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0547_check : check GramData.Hexagon.Block032.half0547 GramData.Hexagon.Block032.half0547Geometry half0547 = true :=
  (Bool.and_eq_true_iff.mp half0547_checked).1
theorem half0547_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0547.rows
    GramData.Hexagon.Block032.half0547Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0547Plan = true :=
  (Bool.and_eq_true_iff.mp half0547_checked).2

private theorem half0548_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0548, GramData.Hexagon.Block032.half0548Geometry, half0548, half0548Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0548_check : check GramData.Hexagon.Block032.half0548 GramData.Hexagon.Block032.half0548Geometry half0548 = true :=
  (Bool.and_eq_true_iff.mp half0548_checked).1
theorem half0548_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0548.rows
    GramData.Hexagon.Block032.half0548Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0548Plan = true :=
  (Bool.and_eq_true_iff.mp half0548_checked).2

private theorem half0549_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0549, GramData.Hexagon.Block032.half0549Geometry, half0549, half0549Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0549_check : check GramData.Hexagon.Block032.half0549 GramData.Hexagon.Block032.half0549Geometry half0549 = true :=
  (Bool.and_eq_true_iff.mp half0549_checked).1
theorem half0549_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0549.rows
    GramData.Hexagon.Block032.half0549Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0549Plan = true :=
  (Bool.and_eq_true_iff.mp half0549_checked).2

private theorem half0550_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0550, GramData.Hexagon.Block032.half0550Geometry, half0550, half0550Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0550_check : check GramData.Hexagon.Block032.half0550 GramData.Hexagon.Block032.half0550Geometry half0550 = true :=
  (Bool.and_eq_true_iff.mp half0550_checked).1
theorem half0550_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0550.rows
    GramData.Hexagon.Block032.half0550Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0550Plan = true :=
  (Bool.and_eq_true_iff.mp half0550_checked).2

private theorem half0551_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block032.half0551, GramData.Hexagon.Block032.half0551Geometry, half0551, half0551Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0551_check : check GramData.Hexagon.Block032.half0551 GramData.Hexagon.Block032.half0551Geometry half0551 = true :=
  (Bool.and_eq_true_iff.mp half0551_checked).1
theorem half0551_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block032.half0551.rows
    GramData.Hexagon.Block032.half0551Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0551Plan = true :=
  (Bool.and_eq_true_iff.mp half0551_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block032
