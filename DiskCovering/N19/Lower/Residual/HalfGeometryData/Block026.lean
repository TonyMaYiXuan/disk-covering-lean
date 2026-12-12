module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block026
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block026
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block026
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy9UK_4Ml~NELI5-Fm:)m_yH?qH&HYUDWE@-rvKM940KeH-DmiSRcT~Z.wjygDgS.DToY7AN5Q8Z,$(I%X%U.aUmJS86LTG=A1WPM6]Y.ogaRE_z:y1?zjV)PuNcE=.Kn%O,3Z2QJsX$g3Yz1HdJr)2_te?/1[?0~@3X_i[ZLcBRt+sFK:uSYfk4($zjJv~kosm2SKq43l0,*tTASwpnKqi8ET6W0GkOf!KKH3N^Le,bh2EPKpfC[BLR7eOl+5]2++SlP&zAFlZ3W)%MNCXvt&1L]phb~V#q$or]-)do32K4!b:#o)dpfqe@,wnI8.!;aA-)1![fDC]H3K0+~fw+LF;.t511Z8=?tJ/:=077W"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0440 : Certificate := decoded.getD 0 defaultCertificate
def half0440Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0441 : Certificate := decoded.getD 1 defaultCertificate
def half0441Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0442 : Certificate := decoded.getD 2 defaultCertificate
def half0442Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0443 : Certificate := decoded.getD 3 defaultCertificate
def half0443Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0444 : Certificate := decoded.getD 4 defaultCertificate
def half0444Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0445 : Certificate := decoded.getD 5 defaultCertificate
def half0445Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0446 : Certificate := decoded.getD 6 defaultCertificate
def half0446Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0447 : Certificate := decoded.getD 7 defaultCertificate
def half0447Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0448 : Certificate := decoded.getD 8 defaultCertificate
def half0448Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0449 : Certificate := decoded.getD 9 defaultCertificate
def half0449Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0450 : Certificate := decoded.getD 10 defaultCertificate
def half0450Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0451 : Certificate := decoded.getD 11 defaultCertificate
def half0451Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0452 : Certificate := decoded.getD 12 defaultCertificate
def half0452Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0453 : Certificate := decoded.getD 13 defaultCertificate
def half0453Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0454 : Certificate := decoded.getD 14 defaultCertificate
def half0454Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0455 : Certificate := decoded.getD 15 defaultCertificate
def half0455Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block026.half0440, GramData.Hexagon.Block026.half0440Geometry, half0440, half0440Plan⟩,
  ⟨GramData.Hexagon.Block026.half0441, GramData.Hexagon.Block026.half0441Geometry, half0441, half0441Plan⟩,
  ⟨GramData.Hexagon.Block026.half0442, GramData.Hexagon.Block026.half0442Geometry, half0442, half0442Plan⟩,
  ⟨GramData.Hexagon.Block026.half0443, GramData.Hexagon.Block026.half0443Geometry, half0443, half0443Plan⟩,
  ⟨GramData.Hexagon.Block026.half0444, GramData.Hexagon.Block026.half0444Geometry, half0444, half0444Plan⟩,
  ⟨GramData.Hexagon.Block026.half0445, GramData.Hexagon.Block026.half0445Geometry, half0445, half0445Plan⟩,
  ⟨GramData.Hexagon.Block026.half0446, GramData.Hexagon.Block026.half0446Geometry, half0446, half0446Plan⟩,
  ⟨GramData.Hexagon.Block026.half0447, GramData.Hexagon.Block026.half0447Geometry, half0447, half0447Plan⟩,
  ⟨GramData.Hexagon.Block026.half0448, GramData.Hexagon.Block026.half0448Geometry, half0448, half0448Plan⟩,
  ⟨GramData.Hexagon.Block026.half0449, GramData.Hexagon.Block026.half0449Geometry, half0449, half0449Plan⟩,
  ⟨GramData.Hexagon.Block026.half0450, GramData.Hexagon.Block026.half0450Geometry, half0450, half0450Plan⟩,
  ⟨GramData.Hexagon.Block026.half0451, GramData.Hexagon.Block026.half0451Geometry, half0451, half0451Plan⟩,
  ⟨GramData.Hexagon.Block026.half0452, GramData.Hexagon.Block026.half0452Geometry, half0452, half0452Plan⟩,
  ⟨GramData.Hexagon.Block026.half0453, GramData.Hexagon.Block026.half0453Geometry, half0453, half0453Plan⟩,
  ⟨GramData.Hexagon.Block026.half0454, GramData.Hexagon.Block026.half0454Geometry, half0454, half0454Plan⟩,
  ⟨GramData.Hexagon.Block026.half0455, GramData.Hexagon.Block026.half0455Geometry, half0455, half0455Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0440_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0440, GramData.Hexagon.Block026.half0440Geometry, half0440, half0440Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0440_check : check GramData.Hexagon.Block026.half0440 GramData.Hexagon.Block026.half0440Geometry half0440 = true :=
  (Bool.and_eq_true_iff.mp half0440_checked).1
theorem half0440_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0440.rows
    GramData.Hexagon.Block026.half0440Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0440Plan = true :=
  (Bool.and_eq_true_iff.mp half0440_checked).2

private theorem half0441_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0441, GramData.Hexagon.Block026.half0441Geometry, half0441, half0441Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0441_check : check GramData.Hexagon.Block026.half0441 GramData.Hexagon.Block026.half0441Geometry half0441 = true :=
  (Bool.and_eq_true_iff.mp half0441_checked).1
theorem half0441_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0441.rows
    GramData.Hexagon.Block026.half0441Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0441Plan = true :=
  (Bool.and_eq_true_iff.mp half0441_checked).2

private theorem half0442_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0442, GramData.Hexagon.Block026.half0442Geometry, half0442, half0442Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0442_check : check GramData.Hexagon.Block026.half0442 GramData.Hexagon.Block026.half0442Geometry half0442 = true :=
  (Bool.and_eq_true_iff.mp half0442_checked).1
theorem half0442_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0442.rows
    GramData.Hexagon.Block026.half0442Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0442Plan = true :=
  (Bool.and_eq_true_iff.mp half0442_checked).2

private theorem half0443_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0443, GramData.Hexagon.Block026.half0443Geometry, half0443, half0443Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0443_check : check GramData.Hexagon.Block026.half0443 GramData.Hexagon.Block026.half0443Geometry half0443 = true :=
  (Bool.and_eq_true_iff.mp half0443_checked).1
theorem half0443_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0443.rows
    GramData.Hexagon.Block026.half0443Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0443Plan = true :=
  (Bool.and_eq_true_iff.mp half0443_checked).2

private theorem half0444_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0444, GramData.Hexagon.Block026.half0444Geometry, half0444, half0444Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0444_check : check GramData.Hexagon.Block026.half0444 GramData.Hexagon.Block026.half0444Geometry half0444 = true :=
  (Bool.and_eq_true_iff.mp half0444_checked).1
theorem half0444_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0444.rows
    GramData.Hexagon.Block026.half0444Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0444Plan = true :=
  (Bool.and_eq_true_iff.mp half0444_checked).2

private theorem half0445_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0445, GramData.Hexagon.Block026.half0445Geometry, half0445, half0445Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0445_check : check GramData.Hexagon.Block026.half0445 GramData.Hexagon.Block026.half0445Geometry half0445 = true :=
  (Bool.and_eq_true_iff.mp half0445_checked).1
theorem half0445_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0445.rows
    GramData.Hexagon.Block026.half0445Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0445Plan = true :=
  (Bool.and_eq_true_iff.mp half0445_checked).2

private theorem half0446_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0446, GramData.Hexagon.Block026.half0446Geometry, half0446, half0446Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0446_check : check GramData.Hexagon.Block026.half0446 GramData.Hexagon.Block026.half0446Geometry half0446 = true :=
  (Bool.and_eq_true_iff.mp half0446_checked).1
theorem half0446_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0446.rows
    GramData.Hexagon.Block026.half0446Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0446Plan = true :=
  (Bool.and_eq_true_iff.mp half0446_checked).2

private theorem half0447_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0447, GramData.Hexagon.Block026.half0447Geometry, half0447, half0447Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0447_check : check GramData.Hexagon.Block026.half0447 GramData.Hexagon.Block026.half0447Geometry half0447 = true :=
  (Bool.and_eq_true_iff.mp half0447_checked).1
theorem half0447_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0447.rows
    GramData.Hexagon.Block026.half0447Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0447Plan = true :=
  (Bool.and_eq_true_iff.mp half0447_checked).2

private theorem half0448_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0448, GramData.Hexagon.Block026.half0448Geometry, half0448, half0448Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0448_check : check GramData.Hexagon.Block026.half0448 GramData.Hexagon.Block026.half0448Geometry half0448 = true :=
  (Bool.and_eq_true_iff.mp half0448_checked).1
theorem half0448_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0448.rows
    GramData.Hexagon.Block026.half0448Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0448Plan = true :=
  (Bool.and_eq_true_iff.mp half0448_checked).2

private theorem half0449_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0449, GramData.Hexagon.Block026.half0449Geometry, half0449, half0449Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0449_check : check GramData.Hexagon.Block026.half0449 GramData.Hexagon.Block026.half0449Geometry half0449 = true :=
  (Bool.and_eq_true_iff.mp half0449_checked).1
theorem half0449_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0449.rows
    GramData.Hexagon.Block026.half0449Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0449Plan = true :=
  (Bool.and_eq_true_iff.mp half0449_checked).2

private theorem half0450_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0450, GramData.Hexagon.Block026.half0450Geometry, half0450, half0450Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0450_check : check GramData.Hexagon.Block026.half0450 GramData.Hexagon.Block026.half0450Geometry half0450 = true :=
  (Bool.and_eq_true_iff.mp half0450_checked).1
theorem half0450_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0450.rows
    GramData.Hexagon.Block026.half0450Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0450Plan = true :=
  (Bool.and_eq_true_iff.mp half0450_checked).2

private theorem half0451_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0451, GramData.Hexagon.Block026.half0451Geometry, half0451, half0451Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0451_check : check GramData.Hexagon.Block026.half0451 GramData.Hexagon.Block026.half0451Geometry half0451 = true :=
  (Bool.and_eq_true_iff.mp half0451_checked).1
theorem half0451_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0451.rows
    GramData.Hexagon.Block026.half0451Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0451Plan = true :=
  (Bool.and_eq_true_iff.mp half0451_checked).2

private theorem half0452_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0452, GramData.Hexagon.Block026.half0452Geometry, half0452, half0452Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0452_check : check GramData.Hexagon.Block026.half0452 GramData.Hexagon.Block026.half0452Geometry half0452 = true :=
  (Bool.and_eq_true_iff.mp half0452_checked).1
theorem half0452_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0452.rows
    GramData.Hexagon.Block026.half0452Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0452Plan = true :=
  (Bool.and_eq_true_iff.mp half0452_checked).2

private theorem half0453_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0453, GramData.Hexagon.Block026.half0453Geometry, half0453, half0453Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0453_check : check GramData.Hexagon.Block026.half0453 GramData.Hexagon.Block026.half0453Geometry half0453 = true :=
  (Bool.and_eq_true_iff.mp half0453_checked).1
theorem half0453_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0453.rows
    GramData.Hexagon.Block026.half0453Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0453Plan = true :=
  (Bool.and_eq_true_iff.mp half0453_checked).2

private theorem half0454_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0454, GramData.Hexagon.Block026.half0454Geometry, half0454, half0454Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0454_check : check GramData.Hexagon.Block026.half0454 GramData.Hexagon.Block026.half0454Geometry half0454 = true :=
  (Bool.and_eq_true_iff.mp half0454_checked).1
theorem half0454_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0454.rows
    GramData.Hexagon.Block026.half0454Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0454Plan = true :=
  (Bool.and_eq_true_iff.mp half0454_checked).2

private theorem half0455_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block026.half0455, GramData.Hexagon.Block026.half0455Geometry, half0455, half0455Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0455_check : check GramData.Hexagon.Block026.half0455 GramData.Hexagon.Block026.half0455Geometry half0455 = true :=
  (Bool.and_eq_true_iff.mp half0455_checked).1
theorem half0455_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block026.half0455.rows
    GramData.Hexagon.Block026.half0455Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0455Plan = true :=
  (Bool.and_eq_true_iff.mp half0455_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block026
