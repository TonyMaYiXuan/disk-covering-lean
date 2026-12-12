module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block035
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block035
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block035
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UKM&cQzj$LI5)~uzx=Wbr_aGD:g#uXl%PHD2bNs0bgGd3ITAy#C8qYfzhm9noR(h,c!fg3d-3/WwoA^*SbQp!N9gMfe-ZgWnU5~;rSIm02iu1Ukx_gBvC=BCh!Knj]OY^03m8nvWqEG0-gNuRuBk/xB#d;PY4QuS!e]%[YTS?/CS~)WvJb8Y&~I&7-a#Sx/)oVc,L=YN~*K-T5q*Of0dVM1#@FW82^~z?=ceBxPYm!j))3=Wef$e#W4N(2*;7fM[?W!z(HP*0t(f1y5K4%mP&1Y]]a=EVYz_S:mdms3y?@?%tFu3b?tszz$~a;2Am36$RJK22(;H6#05^IbU-)MDSwn*y[w8jRcZ~TfP)kOzaSc-mz!W@sE[nAfP+]73ZcK"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0584 : Certificate := decoded.getD 0 defaultCertificate
def half0584Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0585 : Certificate := decoded.getD 1 defaultCertificate
def half0585Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0586 : Certificate := decoded.getD 2 defaultCertificate
def half0586Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0587 : Certificate := decoded.getD 3 defaultCertificate
def half0587Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0588 : Certificate := decoded.getD 4 defaultCertificate
def half0588Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0589 : Certificate := decoded.getD 5 defaultCertificate
def half0589Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0590 : Certificate := decoded.getD 6 defaultCertificate
def half0590Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0591 : Certificate := decoded.getD 7 defaultCertificate
def half0591Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0592 : Certificate := decoded.getD 8 defaultCertificate
def half0592Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0593 : Certificate := decoded.getD 9 defaultCertificate
def half0593Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0594 : Certificate := decoded.getD 10 defaultCertificate
def half0594Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0595 : Certificate := decoded.getD 11 defaultCertificate
def half0595Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0596 : Certificate := decoded.getD 12 defaultCertificate
def half0596Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0597 : Certificate := decoded.getD 13 defaultCertificate
def half0597Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0598 : Certificate := decoded.getD 14 defaultCertificate
def half0598Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0599 : Certificate := decoded.getD 15 defaultCertificate
def half0599Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block035.half0584, GramData.Hexagon.Block035.half0584Geometry, half0584, half0584Plan⟩,
  ⟨GramData.Hexagon.Block035.half0585, GramData.Hexagon.Block035.half0585Geometry, half0585, half0585Plan⟩,
  ⟨GramData.Hexagon.Block035.half0586, GramData.Hexagon.Block035.half0586Geometry, half0586, half0586Plan⟩,
  ⟨GramData.Hexagon.Block035.half0587, GramData.Hexagon.Block035.half0587Geometry, half0587, half0587Plan⟩,
  ⟨GramData.Hexagon.Block035.half0588, GramData.Hexagon.Block035.half0588Geometry, half0588, half0588Plan⟩,
  ⟨GramData.Hexagon.Block035.half0589, GramData.Hexagon.Block035.half0589Geometry, half0589, half0589Plan⟩,
  ⟨GramData.Hexagon.Block035.half0590, GramData.Hexagon.Block035.half0590Geometry, half0590, half0590Plan⟩,
  ⟨GramData.Hexagon.Block035.half0591, GramData.Hexagon.Block035.half0591Geometry, half0591, half0591Plan⟩,
  ⟨GramData.Hexagon.Block035.half0592, GramData.Hexagon.Block035.half0592Geometry, half0592, half0592Plan⟩,
  ⟨GramData.Hexagon.Block035.half0593, GramData.Hexagon.Block035.half0593Geometry, half0593, half0593Plan⟩,
  ⟨GramData.Hexagon.Block035.half0594, GramData.Hexagon.Block035.half0594Geometry, half0594, half0594Plan⟩,
  ⟨GramData.Hexagon.Block035.half0595, GramData.Hexagon.Block035.half0595Geometry, half0595, half0595Plan⟩,
  ⟨GramData.Hexagon.Block035.half0596, GramData.Hexagon.Block035.half0596Geometry, half0596, half0596Plan⟩,
  ⟨GramData.Hexagon.Block035.half0597, GramData.Hexagon.Block035.half0597Geometry, half0597, half0597Plan⟩,
  ⟨GramData.Hexagon.Block035.half0598, GramData.Hexagon.Block035.half0598Geometry, half0598, half0598Plan⟩,
  ⟨GramData.Hexagon.Block035.half0599, GramData.Hexagon.Block035.half0599Geometry, half0599, half0599Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0584_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0584, GramData.Hexagon.Block035.half0584Geometry, half0584, half0584Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0584_check : check GramData.Hexagon.Block035.half0584 GramData.Hexagon.Block035.half0584Geometry half0584 = true :=
  (Bool.and_eq_true_iff.mp half0584_checked).1
theorem half0584_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0584.rows
    GramData.Hexagon.Block035.half0584Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0584Plan = true :=
  (Bool.and_eq_true_iff.mp half0584_checked).2

private theorem half0585_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0585, GramData.Hexagon.Block035.half0585Geometry, half0585, half0585Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0585_check : check GramData.Hexagon.Block035.half0585 GramData.Hexagon.Block035.half0585Geometry half0585 = true :=
  (Bool.and_eq_true_iff.mp half0585_checked).1
theorem half0585_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0585.rows
    GramData.Hexagon.Block035.half0585Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0585Plan = true :=
  (Bool.and_eq_true_iff.mp half0585_checked).2

private theorem half0586_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0586, GramData.Hexagon.Block035.half0586Geometry, half0586, half0586Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0586_check : check GramData.Hexagon.Block035.half0586 GramData.Hexagon.Block035.half0586Geometry half0586 = true :=
  (Bool.and_eq_true_iff.mp half0586_checked).1
theorem half0586_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0586.rows
    GramData.Hexagon.Block035.half0586Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0586Plan = true :=
  (Bool.and_eq_true_iff.mp half0586_checked).2

private theorem half0587_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0587, GramData.Hexagon.Block035.half0587Geometry, half0587, half0587Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0587_check : check GramData.Hexagon.Block035.half0587 GramData.Hexagon.Block035.half0587Geometry half0587 = true :=
  (Bool.and_eq_true_iff.mp half0587_checked).1
theorem half0587_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0587.rows
    GramData.Hexagon.Block035.half0587Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0587Plan = true :=
  (Bool.and_eq_true_iff.mp half0587_checked).2

private theorem half0588_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0588, GramData.Hexagon.Block035.half0588Geometry, half0588, half0588Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0588_check : check GramData.Hexagon.Block035.half0588 GramData.Hexagon.Block035.half0588Geometry half0588 = true :=
  (Bool.and_eq_true_iff.mp half0588_checked).1
theorem half0588_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0588.rows
    GramData.Hexagon.Block035.half0588Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0588Plan = true :=
  (Bool.and_eq_true_iff.mp half0588_checked).2

private theorem half0589_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0589, GramData.Hexagon.Block035.half0589Geometry, half0589, half0589Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0589_check : check GramData.Hexagon.Block035.half0589 GramData.Hexagon.Block035.half0589Geometry half0589 = true :=
  (Bool.and_eq_true_iff.mp half0589_checked).1
theorem half0589_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0589.rows
    GramData.Hexagon.Block035.half0589Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0589Plan = true :=
  (Bool.and_eq_true_iff.mp half0589_checked).2

private theorem half0590_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0590, GramData.Hexagon.Block035.half0590Geometry, half0590, half0590Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0590_check : check GramData.Hexagon.Block035.half0590 GramData.Hexagon.Block035.half0590Geometry half0590 = true :=
  (Bool.and_eq_true_iff.mp half0590_checked).1
theorem half0590_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0590.rows
    GramData.Hexagon.Block035.half0590Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0590Plan = true :=
  (Bool.and_eq_true_iff.mp half0590_checked).2

private theorem half0591_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0591, GramData.Hexagon.Block035.half0591Geometry, half0591, half0591Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0591_check : check GramData.Hexagon.Block035.half0591 GramData.Hexagon.Block035.half0591Geometry half0591 = true :=
  (Bool.and_eq_true_iff.mp half0591_checked).1
theorem half0591_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0591.rows
    GramData.Hexagon.Block035.half0591Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0591Plan = true :=
  (Bool.and_eq_true_iff.mp half0591_checked).2

private theorem half0592_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0592, GramData.Hexagon.Block035.half0592Geometry, half0592, half0592Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0592_check : check GramData.Hexagon.Block035.half0592 GramData.Hexagon.Block035.half0592Geometry half0592 = true :=
  (Bool.and_eq_true_iff.mp half0592_checked).1
theorem half0592_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0592.rows
    GramData.Hexagon.Block035.half0592Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0592Plan = true :=
  (Bool.and_eq_true_iff.mp half0592_checked).2

private theorem half0593_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0593, GramData.Hexagon.Block035.half0593Geometry, half0593, half0593Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0593_check : check GramData.Hexagon.Block035.half0593 GramData.Hexagon.Block035.half0593Geometry half0593 = true :=
  (Bool.and_eq_true_iff.mp half0593_checked).1
theorem half0593_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0593.rows
    GramData.Hexagon.Block035.half0593Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0593Plan = true :=
  (Bool.and_eq_true_iff.mp half0593_checked).2

private theorem half0594_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0594, GramData.Hexagon.Block035.half0594Geometry, half0594, half0594Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0594_check : check GramData.Hexagon.Block035.half0594 GramData.Hexagon.Block035.half0594Geometry half0594 = true :=
  (Bool.and_eq_true_iff.mp half0594_checked).1
theorem half0594_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0594.rows
    GramData.Hexagon.Block035.half0594Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0594Plan = true :=
  (Bool.and_eq_true_iff.mp half0594_checked).2

private theorem half0595_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0595, GramData.Hexagon.Block035.half0595Geometry, half0595, half0595Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0595_check : check GramData.Hexagon.Block035.half0595 GramData.Hexagon.Block035.half0595Geometry half0595 = true :=
  (Bool.and_eq_true_iff.mp half0595_checked).1
theorem half0595_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0595.rows
    GramData.Hexagon.Block035.half0595Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0595Plan = true :=
  (Bool.and_eq_true_iff.mp half0595_checked).2

private theorem half0596_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0596, GramData.Hexagon.Block035.half0596Geometry, half0596, half0596Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0596_check : check GramData.Hexagon.Block035.half0596 GramData.Hexagon.Block035.half0596Geometry half0596 = true :=
  (Bool.and_eq_true_iff.mp half0596_checked).1
theorem half0596_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0596.rows
    GramData.Hexagon.Block035.half0596Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0596Plan = true :=
  (Bool.and_eq_true_iff.mp half0596_checked).2

private theorem half0597_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0597, GramData.Hexagon.Block035.half0597Geometry, half0597, half0597Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0597_check : check GramData.Hexagon.Block035.half0597 GramData.Hexagon.Block035.half0597Geometry half0597 = true :=
  (Bool.and_eq_true_iff.mp half0597_checked).1
theorem half0597_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0597.rows
    GramData.Hexagon.Block035.half0597Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0597Plan = true :=
  (Bool.and_eq_true_iff.mp half0597_checked).2

private theorem half0598_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0598, GramData.Hexagon.Block035.half0598Geometry, half0598, half0598Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0598_check : check GramData.Hexagon.Block035.half0598 GramData.Hexagon.Block035.half0598Geometry half0598 = true :=
  (Bool.and_eq_true_iff.mp half0598_checked).1
theorem half0598_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0598.rows
    GramData.Hexagon.Block035.half0598Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0598Plan = true :=
  (Bool.and_eq_true_iff.mp half0598_checked).2

private theorem half0599_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block035.half0599, GramData.Hexagon.Block035.half0599Geometry, half0599, half0599Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0599_check : check GramData.Hexagon.Block035.half0599 GramData.Hexagon.Block035.half0599Geometry half0599 = true :=
  (Bool.and_eq_true_iff.mp half0599_checked).1
theorem half0599_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block035.half0599.rows
    GramData.Hexagon.Block035.half0599Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0599Plan = true :=
  (Bool.and_eq_true_iff.mp half0599_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block035
