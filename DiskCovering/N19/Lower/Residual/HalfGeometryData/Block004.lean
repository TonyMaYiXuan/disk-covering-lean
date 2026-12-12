module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block004
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block004
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block004
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy92y1#W-GujLI5*Fm@IN8[.luCN=MrO(&]n_R#t3.MsFDQkr+D-#y,l-p0P)KGSCU2bXJ^R;vSjRa4n3rfCh_PL[(rw&5)P;LjjV;YTLjCw=,2CpBN$-W#39i;oA2+0aL)Ni2#Cdk7U3K%H[U)K[h@YcLJk8?)^c6TFTou$9wf;MqS~%&d8nv02v$#vwu=N:a+kHK;DUrfC8tW2%!WRa=fP9sbSVsC3ZaSs:v-nL7RL;Xh2RdpaP),DG(I]$tJU!#ec*gQIG]sSgUFbnHp,b0g8FbQ,BJI08~f_+R)i%BvAt[rU-@G3ITG%Vmk*_635mrLfB!Q22!Q~&bPZ^04Ed[q9g!h1x0*FASwq$?;%+]JunfH0^8TO"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0073 : Certificate := decoded.getD 0 defaultCertificate
def half0073Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0074 : Certificate := decoded.getD 1 defaultCertificate
def half0074Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0075 : Certificate := decoded.getD 2 defaultCertificate
def half0075Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0076 : Certificate := decoded.getD 3 defaultCertificate
def half0076Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0077 : Certificate := decoded.getD 4 defaultCertificate
def half0077Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0078 : Certificate := decoded.getD 5 defaultCertificate
def half0078Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0079 : Certificate := decoded.getD 6 defaultCertificate
def half0079Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0080 : Certificate := decoded.getD 7 defaultCertificate
def half0080Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0081 : Certificate := decoded.getD 8 defaultCertificate
def half0081Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0082 : Certificate := decoded.getD 9 defaultCertificate
def half0082Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0083 : Certificate := decoded.getD 10 defaultCertificate
def half0083Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0084 : Certificate := decoded.getD 11 defaultCertificate
def half0084Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0085 : Certificate := decoded.getD 12 defaultCertificate
def half0085Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0086 : Certificate := decoded.getD 13 defaultCertificate
def half0086Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0087 : Certificate := decoded.getD 14 defaultCertificate
def half0087Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0088 : Certificate := decoded.getD 15 defaultCertificate
def half0088Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block004.half0073, GramData.Hexagon.Block004.half0073Geometry, half0073, half0073Plan⟩,
  ⟨GramData.Hexagon.Block004.half0074, GramData.Hexagon.Block004.half0074Geometry, half0074, half0074Plan⟩,
  ⟨GramData.Hexagon.Block004.half0075, GramData.Hexagon.Block004.half0075Geometry, half0075, half0075Plan⟩,
  ⟨GramData.Hexagon.Block004.half0076, GramData.Hexagon.Block004.half0076Geometry, half0076, half0076Plan⟩,
  ⟨GramData.Hexagon.Block004.half0077, GramData.Hexagon.Block004.half0077Geometry, half0077, half0077Plan⟩,
  ⟨GramData.Hexagon.Block004.half0078, GramData.Hexagon.Block004.half0078Geometry, half0078, half0078Plan⟩,
  ⟨GramData.Hexagon.Block004.half0079, GramData.Hexagon.Block004.half0079Geometry, half0079, half0079Plan⟩,
  ⟨GramData.Hexagon.Block004.half0080, GramData.Hexagon.Block004.half0080Geometry, half0080, half0080Plan⟩,
  ⟨GramData.Hexagon.Block004.half0081, GramData.Hexagon.Block004.half0081Geometry, half0081, half0081Plan⟩,
  ⟨GramData.Hexagon.Block004.half0082, GramData.Hexagon.Block004.half0082Geometry, half0082, half0082Plan⟩,
  ⟨GramData.Hexagon.Block004.half0083, GramData.Hexagon.Block004.half0083Geometry, half0083, half0083Plan⟩,
  ⟨GramData.Hexagon.Block004.half0084, GramData.Hexagon.Block004.half0084Geometry, half0084, half0084Plan⟩,
  ⟨GramData.Hexagon.Block004.half0085, GramData.Hexagon.Block004.half0085Geometry, half0085, half0085Plan⟩,
  ⟨GramData.Hexagon.Block004.half0086, GramData.Hexagon.Block004.half0086Geometry, half0086, half0086Plan⟩,
  ⟨GramData.Hexagon.Block004.half0087, GramData.Hexagon.Block004.half0087Geometry, half0087, half0087Plan⟩,
  ⟨GramData.Hexagon.Block004.half0088, GramData.Hexagon.Block004.half0088Geometry, half0088, half0088Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0073_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0073, GramData.Hexagon.Block004.half0073Geometry, half0073, half0073Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0073_check : check GramData.Hexagon.Block004.half0073 GramData.Hexagon.Block004.half0073Geometry half0073 = true :=
  (Bool.and_eq_true_iff.mp half0073_checked).1
theorem half0073_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0073.rows
    GramData.Hexagon.Block004.half0073Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0073Plan = true :=
  (Bool.and_eq_true_iff.mp half0073_checked).2

private theorem half0074_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0074, GramData.Hexagon.Block004.half0074Geometry, half0074, half0074Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0074_check : check GramData.Hexagon.Block004.half0074 GramData.Hexagon.Block004.half0074Geometry half0074 = true :=
  (Bool.and_eq_true_iff.mp half0074_checked).1
theorem half0074_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0074.rows
    GramData.Hexagon.Block004.half0074Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0074Plan = true :=
  (Bool.and_eq_true_iff.mp half0074_checked).2

private theorem half0075_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0075, GramData.Hexagon.Block004.half0075Geometry, half0075, half0075Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0075_check : check GramData.Hexagon.Block004.half0075 GramData.Hexagon.Block004.half0075Geometry half0075 = true :=
  (Bool.and_eq_true_iff.mp half0075_checked).1
theorem half0075_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0075.rows
    GramData.Hexagon.Block004.half0075Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0075Plan = true :=
  (Bool.and_eq_true_iff.mp half0075_checked).2

private theorem half0076_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0076, GramData.Hexagon.Block004.half0076Geometry, half0076, half0076Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0076_check : check GramData.Hexagon.Block004.half0076 GramData.Hexagon.Block004.half0076Geometry half0076 = true :=
  (Bool.and_eq_true_iff.mp half0076_checked).1
theorem half0076_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0076.rows
    GramData.Hexagon.Block004.half0076Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0076Plan = true :=
  (Bool.and_eq_true_iff.mp half0076_checked).2

private theorem half0077_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0077, GramData.Hexagon.Block004.half0077Geometry, half0077, half0077Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0077_check : check GramData.Hexagon.Block004.half0077 GramData.Hexagon.Block004.half0077Geometry half0077 = true :=
  (Bool.and_eq_true_iff.mp half0077_checked).1
theorem half0077_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0077.rows
    GramData.Hexagon.Block004.half0077Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0077Plan = true :=
  (Bool.and_eq_true_iff.mp half0077_checked).2

private theorem half0078_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0078, GramData.Hexagon.Block004.half0078Geometry, half0078, half0078Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0078_check : check GramData.Hexagon.Block004.half0078 GramData.Hexagon.Block004.half0078Geometry half0078 = true :=
  (Bool.and_eq_true_iff.mp half0078_checked).1
theorem half0078_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0078.rows
    GramData.Hexagon.Block004.half0078Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0078Plan = true :=
  (Bool.and_eq_true_iff.mp half0078_checked).2

private theorem half0079_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0079, GramData.Hexagon.Block004.half0079Geometry, half0079, half0079Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0079_check : check GramData.Hexagon.Block004.half0079 GramData.Hexagon.Block004.half0079Geometry half0079 = true :=
  (Bool.and_eq_true_iff.mp half0079_checked).1
theorem half0079_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0079.rows
    GramData.Hexagon.Block004.half0079Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0079Plan = true :=
  (Bool.and_eq_true_iff.mp half0079_checked).2

private theorem half0080_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0080, GramData.Hexagon.Block004.half0080Geometry, half0080, half0080Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0080_check : check GramData.Hexagon.Block004.half0080 GramData.Hexagon.Block004.half0080Geometry half0080 = true :=
  (Bool.and_eq_true_iff.mp half0080_checked).1
theorem half0080_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0080.rows
    GramData.Hexagon.Block004.half0080Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0080Plan = true :=
  (Bool.and_eq_true_iff.mp half0080_checked).2

private theorem half0081_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0081, GramData.Hexagon.Block004.half0081Geometry, half0081, half0081Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0081_check : check GramData.Hexagon.Block004.half0081 GramData.Hexagon.Block004.half0081Geometry half0081 = true :=
  (Bool.and_eq_true_iff.mp half0081_checked).1
theorem half0081_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0081.rows
    GramData.Hexagon.Block004.half0081Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0081Plan = true :=
  (Bool.and_eq_true_iff.mp half0081_checked).2

private theorem half0082_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0082, GramData.Hexagon.Block004.half0082Geometry, half0082, half0082Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0082_check : check GramData.Hexagon.Block004.half0082 GramData.Hexagon.Block004.half0082Geometry half0082 = true :=
  (Bool.and_eq_true_iff.mp half0082_checked).1
theorem half0082_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0082.rows
    GramData.Hexagon.Block004.half0082Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0082Plan = true :=
  (Bool.and_eq_true_iff.mp half0082_checked).2

private theorem half0083_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0083, GramData.Hexagon.Block004.half0083Geometry, half0083, half0083Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0083_check : check GramData.Hexagon.Block004.half0083 GramData.Hexagon.Block004.half0083Geometry half0083 = true :=
  (Bool.and_eq_true_iff.mp half0083_checked).1
theorem half0083_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0083.rows
    GramData.Hexagon.Block004.half0083Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0083Plan = true :=
  (Bool.and_eq_true_iff.mp half0083_checked).2

private theorem half0084_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0084, GramData.Hexagon.Block004.half0084Geometry, half0084, half0084Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0084_check : check GramData.Hexagon.Block004.half0084 GramData.Hexagon.Block004.half0084Geometry half0084 = true :=
  (Bool.and_eq_true_iff.mp half0084_checked).1
theorem half0084_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0084.rows
    GramData.Hexagon.Block004.half0084Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0084Plan = true :=
  (Bool.and_eq_true_iff.mp half0084_checked).2

private theorem half0085_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0085, GramData.Hexagon.Block004.half0085Geometry, half0085, half0085Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0085_check : check GramData.Hexagon.Block004.half0085 GramData.Hexagon.Block004.half0085Geometry half0085 = true :=
  (Bool.and_eq_true_iff.mp half0085_checked).1
theorem half0085_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0085.rows
    GramData.Hexagon.Block004.half0085Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0085Plan = true :=
  (Bool.and_eq_true_iff.mp half0085_checked).2

private theorem half0086_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0086, GramData.Hexagon.Block004.half0086Geometry, half0086, half0086Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0086_check : check GramData.Hexagon.Block004.half0086 GramData.Hexagon.Block004.half0086Geometry half0086 = true :=
  (Bool.and_eq_true_iff.mp half0086_checked).1
theorem half0086_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0086.rows
    GramData.Hexagon.Block004.half0086Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0086Plan = true :=
  (Bool.and_eq_true_iff.mp half0086_checked).2

private theorem half0087_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0087, GramData.Hexagon.Block004.half0087Geometry, half0087, half0087Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0087_check : check GramData.Hexagon.Block004.half0087 GramData.Hexagon.Block004.half0087Geometry half0087 = true :=
  (Bool.and_eq_true_iff.mp half0087_checked).1
theorem half0087_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0087.rows
    GramData.Hexagon.Block004.half0087Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0087Plan = true :=
  (Bool.and_eq_true_iff.mp half0087_checked).2

private theorem half0088_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block004.half0088, GramData.Hexagon.Block004.half0088Geometry, half0088, half0088Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0088_check : check GramData.Hexagon.Block004.half0088 GramData.Hexagon.Block004.half0088Geometry half0088 = true :=
  (Bool.and_eq_true_iff.mp half0088_checked).1
theorem half0088_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block004.half0088.rows
    GramData.Hexagon.Block004.half0088Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0088Plan = true :=
  (Bool.and_eq_true_iff.mp half0088_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block004
