module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block036
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block036
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block036
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UL15W,uQfLI5)~*dIUzwHvNHhpaJ,Xl%PJD1nyk02yBrK2)jruHeIYP+@R;Se2$4(^w;x]H(i5HeB7aEqkOZEF24Ch:,ykUG;!I!yL!_KvdXzL.K.Hh632fn11_SWC2y-B]siZfQwMeyg*d]k]?g73?%e6j&NLrTd[jz2FO[ll;*PxflD^A3B&,;sQ;)Sss8~M3W2zQ=]6vBWoczEz?u2lV!#Tl15^Jj#vs;?0u6HeYXB7z0H__.PSgk@EYk*&1#nfv02LAesE[ON0L9z=5I@(BBQS#qH/@FPf4jKY5%)$~pDg]G6~Y7(08"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0600 : Certificate := decoded.getD 0 defaultCertificate
def half0600Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0601 : Certificate := decoded.getD 1 defaultCertificate
def half0601Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0602 : Certificate := decoded.getD 2 defaultCertificate
def half0602Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0603 : Certificate := decoded.getD 3 defaultCertificate
def half0603Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0604 : Certificate := decoded.getD 4 defaultCertificate
def half0604Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0605 : Certificate := decoded.getD 5 defaultCertificate
def half0605Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0606 : Certificate := decoded.getD 6 defaultCertificate
def half0606Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0607 : Certificate := decoded.getD 7 defaultCertificate
def half0607Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0608 : Certificate := decoded.getD 8 defaultCertificate
def half0608Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0609 : Certificate := decoded.getD 9 defaultCertificate
def half0609Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0610 : Certificate := decoded.getD 10 defaultCertificate
def half0610Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0611 : Certificate := decoded.getD 11 defaultCertificate
def half0611Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0612 : Certificate := decoded.getD 12 defaultCertificate
def half0612Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0613 : Certificate := decoded.getD 13 defaultCertificate
def half0613Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0614 : Certificate := decoded.getD 14 defaultCertificate
def half0614Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0615 : Certificate := decoded.getD 15 defaultCertificate
def half0615Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block036.half0600, GramData.Hexagon.Block036.half0600Geometry, half0600, half0600Plan⟩,
  ⟨GramData.Hexagon.Block036.half0601, GramData.Hexagon.Block036.half0601Geometry, half0601, half0601Plan⟩,
  ⟨GramData.Hexagon.Block036.half0602, GramData.Hexagon.Block036.half0602Geometry, half0602, half0602Plan⟩,
  ⟨GramData.Hexagon.Block036.half0603, GramData.Hexagon.Block036.half0603Geometry, half0603, half0603Plan⟩,
  ⟨GramData.Hexagon.Block036.half0604, GramData.Hexagon.Block036.half0604Geometry, half0604, half0604Plan⟩,
  ⟨GramData.Hexagon.Block036.half0605, GramData.Hexagon.Block036.half0605Geometry, half0605, half0605Plan⟩,
  ⟨GramData.Hexagon.Block036.half0606, GramData.Hexagon.Block036.half0606Geometry, half0606, half0606Plan⟩,
  ⟨GramData.Hexagon.Block036.half0607, GramData.Hexagon.Block036.half0607Geometry, half0607, half0607Plan⟩,
  ⟨GramData.Hexagon.Block036.half0608, GramData.Hexagon.Block036.half0608Geometry, half0608, half0608Plan⟩,
  ⟨GramData.Hexagon.Block036.half0609, GramData.Hexagon.Block036.half0609Geometry, half0609, half0609Plan⟩,
  ⟨GramData.Hexagon.Block036.half0610, GramData.Hexagon.Block036.half0610Geometry, half0610, half0610Plan⟩,
  ⟨GramData.Hexagon.Block036.half0611, GramData.Hexagon.Block036.half0611Geometry, half0611, half0611Plan⟩,
  ⟨GramData.Hexagon.Block036.half0612, GramData.Hexagon.Block036.half0612Geometry, half0612, half0612Plan⟩,
  ⟨GramData.Hexagon.Block036.half0613, GramData.Hexagon.Block036.half0613Geometry, half0613, half0613Plan⟩,
  ⟨GramData.Hexagon.Block036.half0614, GramData.Hexagon.Block036.half0614Geometry, half0614, half0614Plan⟩,
  ⟨GramData.Hexagon.Block036.half0615, GramData.Hexagon.Block036.half0615Geometry, half0615, half0615Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0600_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0600, GramData.Hexagon.Block036.half0600Geometry, half0600, half0600Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0600_check : check GramData.Hexagon.Block036.half0600 GramData.Hexagon.Block036.half0600Geometry half0600 = true :=
  (Bool.and_eq_true_iff.mp half0600_checked).1
theorem half0600_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0600.rows
    GramData.Hexagon.Block036.half0600Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0600Plan = true :=
  (Bool.and_eq_true_iff.mp half0600_checked).2

private theorem half0601_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0601, GramData.Hexagon.Block036.half0601Geometry, half0601, half0601Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0601_check : check GramData.Hexagon.Block036.half0601 GramData.Hexagon.Block036.half0601Geometry half0601 = true :=
  (Bool.and_eq_true_iff.mp half0601_checked).1
theorem half0601_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0601.rows
    GramData.Hexagon.Block036.half0601Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0601Plan = true :=
  (Bool.and_eq_true_iff.mp half0601_checked).2

private theorem half0602_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0602, GramData.Hexagon.Block036.half0602Geometry, half0602, half0602Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0602_check : check GramData.Hexagon.Block036.half0602 GramData.Hexagon.Block036.half0602Geometry half0602 = true :=
  (Bool.and_eq_true_iff.mp half0602_checked).1
theorem half0602_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0602.rows
    GramData.Hexagon.Block036.half0602Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0602Plan = true :=
  (Bool.and_eq_true_iff.mp half0602_checked).2

private theorem half0603_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0603, GramData.Hexagon.Block036.half0603Geometry, half0603, half0603Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0603_check : check GramData.Hexagon.Block036.half0603 GramData.Hexagon.Block036.half0603Geometry half0603 = true :=
  (Bool.and_eq_true_iff.mp half0603_checked).1
theorem half0603_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0603.rows
    GramData.Hexagon.Block036.half0603Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0603Plan = true :=
  (Bool.and_eq_true_iff.mp half0603_checked).2

private theorem half0604_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0604, GramData.Hexagon.Block036.half0604Geometry, half0604, half0604Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0604_check : check GramData.Hexagon.Block036.half0604 GramData.Hexagon.Block036.half0604Geometry half0604 = true :=
  (Bool.and_eq_true_iff.mp half0604_checked).1
theorem half0604_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0604.rows
    GramData.Hexagon.Block036.half0604Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0604Plan = true :=
  (Bool.and_eq_true_iff.mp half0604_checked).2

private theorem half0605_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0605, GramData.Hexagon.Block036.half0605Geometry, half0605, half0605Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0605_check : check GramData.Hexagon.Block036.half0605 GramData.Hexagon.Block036.half0605Geometry half0605 = true :=
  (Bool.and_eq_true_iff.mp half0605_checked).1
theorem half0605_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0605.rows
    GramData.Hexagon.Block036.half0605Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0605Plan = true :=
  (Bool.and_eq_true_iff.mp half0605_checked).2

private theorem half0606_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0606, GramData.Hexagon.Block036.half0606Geometry, half0606, half0606Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0606_check : check GramData.Hexagon.Block036.half0606 GramData.Hexagon.Block036.half0606Geometry half0606 = true :=
  (Bool.and_eq_true_iff.mp half0606_checked).1
theorem half0606_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0606.rows
    GramData.Hexagon.Block036.half0606Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0606Plan = true :=
  (Bool.and_eq_true_iff.mp half0606_checked).2

private theorem half0607_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0607, GramData.Hexagon.Block036.half0607Geometry, half0607, half0607Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0607_check : check GramData.Hexagon.Block036.half0607 GramData.Hexagon.Block036.half0607Geometry half0607 = true :=
  (Bool.and_eq_true_iff.mp half0607_checked).1
theorem half0607_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0607.rows
    GramData.Hexagon.Block036.half0607Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0607Plan = true :=
  (Bool.and_eq_true_iff.mp half0607_checked).2

private theorem half0608_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0608, GramData.Hexagon.Block036.half0608Geometry, half0608, half0608Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0608_check : check GramData.Hexagon.Block036.half0608 GramData.Hexagon.Block036.half0608Geometry half0608 = true :=
  (Bool.and_eq_true_iff.mp half0608_checked).1
theorem half0608_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0608.rows
    GramData.Hexagon.Block036.half0608Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0608Plan = true :=
  (Bool.and_eq_true_iff.mp half0608_checked).2

private theorem half0609_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0609, GramData.Hexagon.Block036.half0609Geometry, half0609, half0609Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0609_check : check GramData.Hexagon.Block036.half0609 GramData.Hexagon.Block036.half0609Geometry half0609 = true :=
  (Bool.and_eq_true_iff.mp half0609_checked).1
theorem half0609_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0609.rows
    GramData.Hexagon.Block036.half0609Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0609Plan = true :=
  (Bool.and_eq_true_iff.mp half0609_checked).2

private theorem half0610_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0610, GramData.Hexagon.Block036.half0610Geometry, half0610, half0610Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0610_check : check GramData.Hexagon.Block036.half0610 GramData.Hexagon.Block036.half0610Geometry half0610 = true :=
  (Bool.and_eq_true_iff.mp half0610_checked).1
theorem half0610_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0610.rows
    GramData.Hexagon.Block036.half0610Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0610Plan = true :=
  (Bool.and_eq_true_iff.mp half0610_checked).2

private theorem half0611_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0611, GramData.Hexagon.Block036.half0611Geometry, half0611, half0611Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0611_check : check GramData.Hexagon.Block036.half0611 GramData.Hexagon.Block036.half0611Geometry half0611 = true :=
  (Bool.and_eq_true_iff.mp half0611_checked).1
theorem half0611_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0611.rows
    GramData.Hexagon.Block036.half0611Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0611Plan = true :=
  (Bool.and_eq_true_iff.mp half0611_checked).2

private theorem half0612_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0612, GramData.Hexagon.Block036.half0612Geometry, half0612, half0612Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0612_check : check GramData.Hexagon.Block036.half0612 GramData.Hexagon.Block036.half0612Geometry half0612 = true :=
  (Bool.and_eq_true_iff.mp half0612_checked).1
theorem half0612_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0612.rows
    GramData.Hexagon.Block036.half0612Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0612Plan = true :=
  (Bool.and_eq_true_iff.mp half0612_checked).2

private theorem half0613_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0613, GramData.Hexagon.Block036.half0613Geometry, half0613, half0613Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0613_check : check GramData.Hexagon.Block036.half0613 GramData.Hexagon.Block036.half0613Geometry half0613 = true :=
  (Bool.and_eq_true_iff.mp half0613_checked).1
theorem half0613_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0613.rows
    GramData.Hexagon.Block036.half0613Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0613Plan = true :=
  (Bool.and_eq_true_iff.mp half0613_checked).2

private theorem half0614_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0614, GramData.Hexagon.Block036.half0614Geometry, half0614, half0614Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0614_check : check GramData.Hexagon.Block036.half0614 GramData.Hexagon.Block036.half0614Geometry half0614 = true :=
  (Bool.and_eq_true_iff.mp half0614_checked).1
theorem half0614_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0614.rows
    GramData.Hexagon.Block036.half0614Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0614Plan = true :=
  (Bool.and_eq_true_iff.mp half0614_checked).2

private theorem half0615_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block036.half0615, GramData.Hexagon.Block036.half0615Geometry, half0615, half0615Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0615_check : check GramData.Hexagon.Block036.half0615 GramData.Hexagon.Block036.half0615Geometry half0615 = true :=
  (Bool.and_eq_true_iff.mp half0615_checked).1
theorem half0615_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block036.half0615.rows
    GramData.Hexagon.Block036.half0615Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0615Plan = true :=
  (Bool.and_eq_true_iff.mp half0615_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block036
