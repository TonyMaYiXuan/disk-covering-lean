module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block028
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block028
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block028
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(1@A/%9UL1OMPnZxLI5-G/pQf!xjgGNp%DVy(Aj!WqBkwt3-ldZY4l0_VcHpV$i,9yt-]r@rOR)m(Cvfa,62[hz@z(,01Yz1h;oMWB8XT3hzynS3K0+[K*)fp0SLqelxa$sS?D1X1QW6W28~UC?%f13kO(LAK]x/Ypan#L/hVOhs9(%,LCJKtAr4(e0A,b%x_2Hd!(:p*%%;4V8e6wpthGP.&=j?PU=CVpLYM%E21@e8P[]kSG9W5%.*=,!w69nF[&sFLe-EK&WPubQaEX^Be25e;Obkm~4/pYJ!*1pDt:^fYP**#A2M@;920#Tu7.M2kc9xDjpIB[J2qPd0-+R2%hE(~5*Ild=fW+N@!V*F)2GM~86$lE#fT$S&1OSF"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0472 : Certificate := decoded.getD 0 defaultCertificate
def half0472Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0473 : Certificate := decoded.getD 1 defaultCertificate
def half0473Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0474 : Certificate := decoded.getD 2 defaultCertificate
def half0474Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0475 : Certificate := decoded.getD 3 defaultCertificate
def half0475Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0476 : Certificate := decoded.getD 4 defaultCertificate
def half0476Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0477 : Certificate := decoded.getD 5 defaultCertificate
def half0477Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0478 : Certificate := decoded.getD 6 defaultCertificate
def half0478Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0479 : Certificate := decoded.getD 7 defaultCertificate
def half0479Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0480 : Certificate := decoded.getD 8 defaultCertificate
def half0480Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0481 : Certificate := decoded.getD 9 defaultCertificate
def half0481Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0482 : Certificate := decoded.getD 10 defaultCertificate
def half0482Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0483 : Certificate := decoded.getD 11 defaultCertificate
def half0483Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0484 : Certificate := decoded.getD 12 defaultCertificate
def half0484Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0485 : Certificate := decoded.getD 13 defaultCertificate
def half0485Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0486 : Certificate := decoded.getD 14 defaultCertificate
def half0486Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0487 : Certificate := decoded.getD 15 defaultCertificate
def half0487Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block028.half0472, GramData.Hexagon.Block028.half0472Geometry, half0472, half0472Plan⟩,
  ⟨GramData.Hexagon.Block028.half0473, GramData.Hexagon.Block028.half0473Geometry, half0473, half0473Plan⟩,
  ⟨GramData.Hexagon.Block028.half0474, GramData.Hexagon.Block028.half0474Geometry, half0474, half0474Plan⟩,
  ⟨GramData.Hexagon.Block028.half0475, GramData.Hexagon.Block028.half0475Geometry, half0475, half0475Plan⟩,
  ⟨GramData.Hexagon.Block028.half0476, GramData.Hexagon.Block028.half0476Geometry, half0476, half0476Plan⟩,
  ⟨GramData.Hexagon.Block028.half0477, GramData.Hexagon.Block028.half0477Geometry, half0477, half0477Plan⟩,
  ⟨GramData.Hexagon.Block028.half0478, GramData.Hexagon.Block028.half0478Geometry, half0478, half0478Plan⟩,
  ⟨GramData.Hexagon.Block028.half0479, GramData.Hexagon.Block028.half0479Geometry, half0479, half0479Plan⟩,
  ⟨GramData.Hexagon.Block028.half0480, GramData.Hexagon.Block028.half0480Geometry, half0480, half0480Plan⟩,
  ⟨GramData.Hexagon.Block028.half0481, GramData.Hexagon.Block028.half0481Geometry, half0481, half0481Plan⟩,
  ⟨GramData.Hexagon.Block028.half0482, GramData.Hexagon.Block028.half0482Geometry, half0482, half0482Plan⟩,
  ⟨GramData.Hexagon.Block028.half0483, GramData.Hexagon.Block028.half0483Geometry, half0483, half0483Plan⟩,
  ⟨GramData.Hexagon.Block028.half0484, GramData.Hexagon.Block028.half0484Geometry, half0484, half0484Plan⟩,
  ⟨GramData.Hexagon.Block028.half0485, GramData.Hexagon.Block028.half0485Geometry, half0485, half0485Plan⟩,
  ⟨GramData.Hexagon.Block028.half0486, GramData.Hexagon.Block028.half0486Geometry, half0486, half0486Plan⟩,
  ⟨GramData.Hexagon.Block028.half0487, GramData.Hexagon.Block028.half0487Geometry, half0487, half0487Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0472_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0472, GramData.Hexagon.Block028.half0472Geometry, half0472, half0472Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0472_check : check GramData.Hexagon.Block028.half0472 GramData.Hexagon.Block028.half0472Geometry half0472 = true :=
  (Bool.and_eq_true_iff.mp half0472_checked).1
theorem half0472_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0472.rows
    GramData.Hexagon.Block028.half0472Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0472Plan = true :=
  (Bool.and_eq_true_iff.mp half0472_checked).2

private theorem half0473_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0473, GramData.Hexagon.Block028.half0473Geometry, half0473, half0473Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0473_check : check GramData.Hexagon.Block028.half0473 GramData.Hexagon.Block028.half0473Geometry half0473 = true :=
  (Bool.and_eq_true_iff.mp half0473_checked).1
theorem half0473_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0473.rows
    GramData.Hexagon.Block028.half0473Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0473Plan = true :=
  (Bool.and_eq_true_iff.mp half0473_checked).2

private theorem half0474_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0474, GramData.Hexagon.Block028.half0474Geometry, half0474, half0474Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0474_check : check GramData.Hexagon.Block028.half0474 GramData.Hexagon.Block028.half0474Geometry half0474 = true :=
  (Bool.and_eq_true_iff.mp half0474_checked).1
theorem half0474_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0474.rows
    GramData.Hexagon.Block028.half0474Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0474Plan = true :=
  (Bool.and_eq_true_iff.mp half0474_checked).2

private theorem half0475_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0475, GramData.Hexagon.Block028.half0475Geometry, half0475, half0475Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0475_check : check GramData.Hexagon.Block028.half0475 GramData.Hexagon.Block028.half0475Geometry half0475 = true :=
  (Bool.and_eq_true_iff.mp half0475_checked).1
theorem half0475_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0475.rows
    GramData.Hexagon.Block028.half0475Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0475Plan = true :=
  (Bool.and_eq_true_iff.mp half0475_checked).2

private theorem half0476_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0476, GramData.Hexagon.Block028.half0476Geometry, half0476, half0476Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0476_check : check GramData.Hexagon.Block028.half0476 GramData.Hexagon.Block028.half0476Geometry half0476 = true :=
  (Bool.and_eq_true_iff.mp half0476_checked).1
theorem half0476_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0476.rows
    GramData.Hexagon.Block028.half0476Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0476Plan = true :=
  (Bool.and_eq_true_iff.mp half0476_checked).2

private theorem half0477_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0477, GramData.Hexagon.Block028.half0477Geometry, half0477, half0477Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0477_check : check GramData.Hexagon.Block028.half0477 GramData.Hexagon.Block028.half0477Geometry half0477 = true :=
  (Bool.and_eq_true_iff.mp half0477_checked).1
theorem half0477_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0477.rows
    GramData.Hexagon.Block028.half0477Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0477Plan = true :=
  (Bool.and_eq_true_iff.mp half0477_checked).2

private theorem half0478_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0478, GramData.Hexagon.Block028.half0478Geometry, half0478, half0478Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0478_check : check GramData.Hexagon.Block028.half0478 GramData.Hexagon.Block028.half0478Geometry half0478 = true :=
  (Bool.and_eq_true_iff.mp half0478_checked).1
theorem half0478_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0478.rows
    GramData.Hexagon.Block028.half0478Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0478Plan = true :=
  (Bool.and_eq_true_iff.mp half0478_checked).2

private theorem half0479_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0479, GramData.Hexagon.Block028.half0479Geometry, half0479, half0479Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0479_check : check GramData.Hexagon.Block028.half0479 GramData.Hexagon.Block028.half0479Geometry half0479 = true :=
  (Bool.and_eq_true_iff.mp half0479_checked).1
theorem half0479_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0479.rows
    GramData.Hexagon.Block028.half0479Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0479Plan = true :=
  (Bool.and_eq_true_iff.mp half0479_checked).2

private theorem half0480_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0480, GramData.Hexagon.Block028.half0480Geometry, half0480, half0480Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0480_check : check GramData.Hexagon.Block028.half0480 GramData.Hexagon.Block028.half0480Geometry half0480 = true :=
  (Bool.and_eq_true_iff.mp half0480_checked).1
theorem half0480_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0480.rows
    GramData.Hexagon.Block028.half0480Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0480Plan = true :=
  (Bool.and_eq_true_iff.mp half0480_checked).2

private theorem half0481_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0481, GramData.Hexagon.Block028.half0481Geometry, half0481, half0481Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0481_check : check GramData.Hexagon.Block028.half0481 GramData.Hexagon.Block028.half0481Geometry half0481 = true :=
  (Bool.and_eq_true_iff.mp half0481_checked).1
theorem half0481_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0481.rows
    GramData.Hexagon.Block028.half0481Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0481Plan = true :=
  (Bool.and_eq_true_iff.mp half0481_checked).2

private theorem half0482_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0482, GramData.Hexagon.Block028.half0482Geometry, half0482, half0482Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0482_check : check GramData.Hexagon.Block028.half0482 GramData.Hexagon.Block028.half0482Geometry half0482 = true :=
  (Bool.and_eq_true_iff.mp half0482_checked).1
theorem half0482_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0482.rows
    GramData.Hexagon.Block028.half0482Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0482Plan = true :=
  (Bool.and_eq_true_iff.mp half0482_checked).2

private theorem half0483_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0483, GramData.Hexagon.Block028.half0483Geometry, half0483, half0483Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0483_check : check GramData.Hexagon.Block028.half0483 GramData.Hexagon.Block028.half0483Geometry half0483 = true :=
  (Bool.and_eq_true_iff.mp half0483_checked).1
theorem half0483_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0483.rows
    GramData.Hexagon.Block028.half0483Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0483Plan = true :=
  (Bool.and_eq_true_iff.mp half0483_checked).2

private theorem half0484_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0484, GramData.Hexagon.Block028.half0484Geometry, half0484, half0484Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0484_check : check GramData.Hexagon.Block028.half0484 GramData.Hexagon.Block028.half0484Geometry half0484 = true :=
  (Bool.and_eq_true_iff.mp half0484_checked).1
theorem half0484_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0484.rows
    GramData.Hexagon.Block028.half0484Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0484Plan = true :=
  (Bool.and_eq_true_iff.mp half0484_checked).2

private theorem half0485_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0485, GramData.Hexagon.Block028.half0485Geometry, half0485, half0485Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0485_check : check GramData.Hexagon.Block028.half0485 GramData.Hexagon.Block028.half0485Geometry half0485 = true :=
  (Bool.and_eq_true_iff.mp half0485_checked).1
theorem half0485_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0485.rows
    GramData.Hexagon.Block028.half0485Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0485Plan = true :=
  (Bool.and_eq_true_iff.mp half0485_checked).2

private theorem half0486_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0486, GramData.Hexagon.Block028.half0486Geometry, half0486, half0486Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0486_check : check GramData.Hexagon.Block028.half0486 GramData.Hexagon.Block028.half0486Geometry half0486 = true :=
  (Bool.and_eq_true_iff.mp half0486_checked).1
theorem half0486_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0486.rows
    GramData.Hexagon.Block028.half0486Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0486Plan = true :=
  (Bool.and_eq_true_iff.mp half0486_checked).2

private theorem half0487_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block028.half0487, GramData.Hexagon.Block028.half0487Geometry, half0487, half0487Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0487_check : check GramData.Hexagon.Block028.half0487 GramData.Hexagon.Block028.half0487Geometry half0487 = true :=
  (Bool.and_eq_true_iff.mp half0487_checked).1
theorem half0487_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block028.half0487.rows
    GramData.Hexagon.Block028.half0487Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0487Plan = true :=
  (Bool.and_eq_true_iff.mp half0487_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block028
