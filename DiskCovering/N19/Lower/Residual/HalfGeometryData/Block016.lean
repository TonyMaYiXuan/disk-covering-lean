module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block016
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block016
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block016
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15Ry7^ULI5*Gm:)0(x]QO8D:g!$Xl%19D2^rx0]:qUC.V)ah~p0AxUX2fE?VRByt+Uy5tZuy%WFL@uXKfEgMn;ORsb4hY~;ToBP!g:r5US)MG(RQ00S%He*(5+4rZ7-mXAEQVC@=,Sj)/mshV#LgaqM$-S7KbfT:1mL.K.Th632en11]+WC2y-QM%*Fdczw@T:%8xc2AWmJZrdkUnib/T5pfBf037I0.)X8kAMb8Dr[Mr0Z/+1s?_0wU#y=2sil&eihsaGNL)H#cy[D@dBJiJHfT.U3=*SLOE:^Q!~oNQ02u=c]]a=RK.I#_Mb..Gv=)0Z+FRN(AO%*SAi=L=eRmVg++z-WK+iwjf.=NJV*@YFfC@]KFhEoe04ll&iV!%6aNfq=U_CPI7z)K^"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0277 : Certificate := decoded.getD 0 defaultCertificate
def half0277Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0278 : Certificate := decoded.getD 1 defaultCertificate
def half0278Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0279 : Certificate := decoded.getD 2 defaultCertificate
def half0279Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0280 : Certificate := decoded.getD 3 defaultCertificate
def half0280Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0281 : Certificate := decoded.getD 4 defaultCertificate
def half0281Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0285 : Certificate := decoded.getD 5 defaultCertificate
def half0285Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0286 : Certificate := decoded.getD 6 defaultCertificate
def half0286Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0287 : Certificate := decoded.getD 7 defaultCertificate
def half0287Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0288 : Certificate := decoded.getD 8 defaultCertificate
def half0288Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0289 : Certificate := decoded.getD 9 defaultCertificate
def half0289Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0290 : Certificate := decoded.getD 10 defaultCertificate
def half0290Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0291 : Certificate := decoded.getD 11 defaultCertificate
def half0291Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0292 : Certificate := decoded.getD 12 defaultCertificate
def half0292Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0293 : Certificate := decoded.getD 13 defaultCertificate
def half0293Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0294 : Certificate := decoded.getD 14 defaultCertificate
def half0294Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0295 : Certificate := decoded.getD 15 defaultCertificate
def half0295Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block016.half0277, GramData.Hexagon.Block016.half0277Geometry, half0277, half0277Plan⟩,
  ⟨GramData.Hexagon.Block016.half0278, GramData.Hexagon.Block016.half0278Geometry, half0278, half0278Plan⟩,
  ⟨GramData.Hexagon.Block016.half0279, GramData.Hexagon.Block016.half0279Geometry, half0279, half0279Plan⟩,
  ⟨GramData.Hexagon.Block016.half0280, GramData.Hexagon.Block016.half0280Geometry, half0280, half0280Plan⟩,
  ⟨GramData.Hexagon.Block016.half0281, GramData.Hexagon.Block016.half0281Geometry, half0281, half0281Plan⟩,
  ⟨GramData.Hexagon.Block016.half0285, GramData.Hexagon.Block016.half0285Geometry, half0285, half0285Plan⟩,
  ⟨GramData.Hexagon.Block016.half0286, GramData.Hexagon.Block016.half0286Geometry, half0286, half0286Plan⟩,
  ⟨GramData.Hexagon.Block016.half0287, GramData.Hexagon.Block016.half0287Geometry, half0287, half0287Plan⟩,
  ⟨GramData.Hexagon.Block016.half0288, GramData.Hexagon.Block016.half0288Geometry, half0288, half0288Plan⟩,
  ⟨GramData.Hexagon.Block016.half0289, GramData.Hexagon.Block016.half0289Geometry, half0289, half0289Plan⟩,
  ⟨GramData.Hexagon.Block016.half0290, GramData.Hexagon.Block016.half0290Geometry, half0290, half0290Plan⟩,
  ⟨GramData.Hexagon.Block016.half0291, GramData.Hexagon.Block016.half0291Geometry, half0291, half0291Plan⟩,
  ⟨GramData.Hexagon.Block016.half0292, GramData.Hexagon.Block016.half0292Geometry, half0292, half0292Plan⟩,
  ⟨GramData.Hexagon.Block016.half0293, GramData.Hexagon.Block016.half0293Geometry, half0293, half0293Plan⟩,
  ⟨GramData.Hexagon.Block016.half0294, GramData.Hexagon.Block016.half0294Geometry, half0294, half0294Plan⟩,
  ⟨GramData.Hexagon.Block016.half0295, GramData.Hexagon.Block016.half0295Geometry, half0295, half0295Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0277_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0277, GramData.Hexagon.Block016.half0277Geometry, half0277, half0277Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0277_check : check GramData.Hexagon.Block016.half0277 GramData.Hexagon.Block016.half0277Geometry half0277 = true :=
  (Bool.and_eq_true_iff.mp half0277_checked).1
theorem half0277_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0277.rows
    GramData.Hexagon.Block016.half0277Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0277Plan = true :=
  (Bool.and_eq_true_iff.mp half0277_checked).2

private theorem half0278_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0278, GramData.Hexagon.Block016.half0278Geometry, half0278, half0278Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0278_check : check GramData.Hexagon.Block016.half0278 GramData.Hexagon.Block016.half0278Geometry half0278 = true :=
  (Bool.and_eq_true_iff.mp half0278_checked).1
theorem half0278_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0278.rows
    GramData.Hexagon.Block016.half0278Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0278Plan = true :=
  (Bool.and_eq_true_iff.mp half0278_checked).2

private theorem half0279_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0279, GramData.Hexagon.Block016.half0279Geometry, half0279, half0279Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0279_check : check GramData.Hexagon.Block016.half0279 GramData.Hexagon.Block016.half0279Geometry half0279 = true :=
  (Bool.and_eq_true_iff.mp half0279_checked).1
theorem half0279_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0279.rows
    GramData.Hexagon.Block016.half0279Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0279Plan = true :=
  (Bool.and_eq_true_iff.mp half0279_checked).2

private theorem half0280_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0280, GramData.Hexagon.Block016.half0280Geometry, half0280, half0280Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0280_check : check GramData.Hexagon.Block016.half0280 GramData.Hexagon.Block016.half0280Geometry half0280 = true :=
  (Bool.and_eq_true_iff.mp half0280_checked).1
theorem half0280_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0280.rows
    GramData.Hexagon.Block016.half0280Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0280Plan = true :=
  (Bool.and_eq_true_iff.mp half0280_checked).2

private theorem half0281_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0281, GramData.Hexagon.Block016.half0281Geometry, half0281, half0281Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0281_check : check GramData.Hexagon.Block016.half0281 GramData.Hexagon.Block016.half0281Geometry half0281 = true :=
  (Bool.and_eq_true_iff.mp half0281_checked).1
theorem half0281_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0281.rows
    GramData.Hexagon.Block016.half0281Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0281Plan = true :=
  (Bool.and_eq_true_iff.mp half0281_checked).2

private theorem half0285_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0285, GramData.Hexagon.Block016.half0285Geometry, half0285, half0285Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0285_check : check GramData.Hexagon.Block016.half0285 GramData.Hexagon.Block016.half0285Geometry half0285 = true :=
  (Bool.and_eq_true_iff.mp half0285_checked).1
theorem half0285_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0285.rows
    GramData.Hexagon.Block016.half0285Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0285Plan = true :=
  (Bool.and_eq_true_iff.mp half0285_checked).2

private theorem half0286_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0286, GramData.Hexagon.Block016.half0286Geometry, half0286, half0286Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0286_check : check GramData.Hexagon.Block016.half0286 GramData.Hexagon.Block016.half0286Geometry half0286 = true :=
  (Bool.and_eq_true_iff.mp half0286_checked).1
theorem half0286_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0286.rows
    GramData.Hexagon.Block016.half0286Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0286Plan = true :=
  (Bool.and_eq_true_iff.mp half0286_checked).2

private theorem half0287_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0287, GramData.Hexagon.Block016.half0287Geometry, half0287, half0287Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0287_check : check GramData.Hexagon.Block016.half0287 GramData.Hexagon.Block016.half0287Geometry half0287 = true :=
  (Bool.and_eq_true_iff.mp half0287_checked).1
theorem half0287_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0287.rows
    GramData.Hexagon.Block016.half0287Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0287Plan = true :=
  (Bool.and_eq_true_iff.mp half0287_checked).2

private theorem half0288_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0288, GramData.Hexagon.Block016.half0288Geometry, half0288, half0288Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0288_check : check GramData.Hexagon.Block016.half0288 GramData.Hexagon.Block016.half0288Geometry half0288 = true :=
  (Bool.and_eq_true_iff.mp half0288_checked).1
theorem half0288_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0288.rows
    GramData.Hexagon.Block016.half0288Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0288Plan = true :=
  (Bool.and_eq_true_iff.mp half0288_checked).2

private theorem half0289_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0289, GramData.Hexagon.Block016.half0289Geometry, half0289, half0289Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0289_check : check GramData.Hexagon.Block016.half0289 GramData.Hexagon.Block016.half0289Geometry half0289 = true :=
  (Bool.and_eq_true_iff.mp half0289_checked).1
theorem half0289_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0289.rows
    GramData.Hexagon.Block016.half0289Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0289Plan = true :=
  (Bool.and_eq_true_iff.mp half0289_checked).2

private theorem half0290_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0290, GramData.Hexagon.Block016.half0290Geometry, half0290, half0290Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0290_check : check GramData.Hexagon.Block016.half0290 GramData.Hexagon.Block016.half0290Geometry half0290 = true :=
  (Bool.and_eq_true_iff.mp half0290_checked).1
theorem half0290_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0290.rows
    GramData.Hexagon.Block016.half0290Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0290Plan = true :=
  (Bool.and_eq_true_iff.mp half0290_checked).2

private theorem half0291_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0291, GramData.Hexagon.Block016.half0291Geometry, half0291, half0291Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0291_check : check GramData.Hexagon.Block016.half0291 GramData.Hexagon.Block016.half0291Geometry half0291 = true :=
  (Bool.and_eq_true_iff.mp half0291_checked).1
theorem half0291_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0291.rows
    GramData.Hexagon.Block016.half0291Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0291Plan = true :=
  (Bool.and_eq_true_iff.mp half0291_checked).2

private theorem half0292_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0292, GramData.Hexagon.Block016.half0292Geometry, half0292, half0292Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0292_check : check GramData.Hexagon.Block016.half0292 GramData.Hexagon.Block016.half0292Geometry half0292 = true :=
  (Bool.and_eq_true_iff.mp half0292_checked).1
theorem half0292_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0292.rows
    GramData.Hexagon.Block016.half0292Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0292Plan = true :=
  (Bool.and_eq_true_iff.mp half0292_checked).2

private theorem half0293_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0293, GramData.Hexagon.Block016.half0293Geometry, half0293, half0293Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0293_check : check GramData.Hexagon.Block016.half0293 GramData.Hexagon.Block016.half0293Geometry half0293 = true :=
  (Bool.and_eq_true_iff.mp half0293_checked).1
theorem half0293_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0293.rows
    GramData.Hexagon.Block016.half0293Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0293Plan = true :=
  (Bool.and_eq_true_iff.mp half0293_checked).2

private theorem half0294_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0294, GramData.Hexagon.Block016.half0294Geometry, half0294, half0294Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0294_check : check GramData.Hexagon.Block016.half0294 GramData.Hexagon.Block016.half0294Geometry half0294 = true :=
  (Bool.and_eq_true_iff.mp half0294_checked).1
theorem half0294_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0294.rows
    GramData.Hexagon.Block016.half0294Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0294Plan = true :=
  (Bool.and_eq_true_iff.mp half0294_checked).2

private theorem half0295_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block016.half0295, GramData.Hexagon.Block016.half0295Geometry, half0295, half0295Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0295_check : check GramData.Hexagon.Block016.half0295 GramData.Hexagon.Block016.half0295Geometry half0295 = true :=
  (Bool.and_eq_true_iff.mp half0295_checked).1
theorem half0295_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block016.half0295.rows
    GramData.Hexagon.Block016.half0295Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0295Plan = true :=
  (Bool.and_eq_true_iff.mp half0295_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block016
