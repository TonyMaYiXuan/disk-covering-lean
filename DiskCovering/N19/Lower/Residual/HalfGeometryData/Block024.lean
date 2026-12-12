module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block024
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block024
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block024
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy92*!0RW%.SLI5-0Ocy[_UBv9kXJpA1YbXL[e:j)!2J?rGWeYhEk43Yx-r6.F!JUplIAureGV0z.YuzDPVBlLBWH1pKWXV(j*Z;@aASwrHKqi8ET6W0GkOfE4)x:)xe?V@k,~xZMr#yiV3LUb;MYBvo#/fVD9*t/*8Fz-7J0f=ufSfQDncxAC0-QY!ASwr9;wE#p=6%ArumwlUs%Qu;47Y,TL5_P:U-;5*6%qmrnt_]~jpEwaW4sWl0H__.M1X=BAVDAn6+FTWHq*nns%tm(]WpSv1QPV1D+mNe:-P0Cg9HUYfC8hSt8D=Zk!rD62qhim0C"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0408 : Certificate := decoded.getD 0 defaultCertificate
def half0408Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0409 : Certificate := decoded.getD 1 defaultCertificate
def half0409Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0410 : Certificate := decoded.getD 2 defaultCertificate
def half0410Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0411 : Certificate := decoded.getD 3 defaultCertificate
def half0411Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0412 : Certificate := decoded.getD 4 defaultCertificate
def half0412Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0413 : Certificate := decoded.getD 5 defaultCertificate
def half0413Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0414 : Certificate := decoded.getD 6 defaultCertificate
def half0414Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0415 : Certificate := decoded.getD 7 defaultCertificate
def half0415Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0416 : Certificate := decoded.getD 8 defaultCertificate
def half0416Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0417 : Certificate := decoded.getD 9 defaultCertificate
def half0417Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0418 : Certificate := decoded.getD 10 defaultCertificate
def half0418Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0419 : Certificate := decoded.getD 11 defaultCertificate
def half0419Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0420 : Certificate := decoded.getD 12 defaultCertificate
def half0420Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0421 : Certificate := decoded.getD 13 defaultCertificate
def half0421Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0422 : Certificate := decoded.getD 14 defaultCertificate
def half0422Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0423 : Certificate := decoded.getD 15 defaultCertificate
def half0423Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block024.half0408, GramData.Hexagon.Block024.half0408Geometry, half0408, half0408Plan⟩,
  ⟨GramData.Hexagon.Block024.half0409, GramData.Hexagon.Block024.half0409Geometry, half0409, half0409Plan⟩,
  ⟨GramData.Hexagon.Block024.half0410, GramData.Hexagon.Block024.half0410Geometry, half0410, half0410Plan⟩,
  ⟨GramData.Hexagon.Block024.half0411, GramData.Hexagon.Block024.half0411Geometry, half0411, half0411Plan⟩,
  ⟨GramData.Hexagon.Block024.half0412, GramData.Hexagon.Block024.half0412Geometry, half0412, half0412Plan⟩,
  ⟨GramData.Hexagon.Block024.half0413, GramData.Hexagon.Block024.half0413Geometry, half0413, half0413Plan⟩,
  ⟨GramData.Hexagon.Block024.half0414, GramData.Hexagon.Block024.half0414Geometry, half0414, half0414Plan⟩,
  ⟨GramData.Hexagon.Block024.half0415, GramData.Hexagon.Block024.half0415Geometry, half0415, half0415Plan⟩,
  ⟨GramData.Hexagon.Block024.half0416, GramData.Hexagon.Block024.half0416Geometry, half0416, half0416Plan⟩,
  ⟨GramData.Hexagon.Block024.half0417, GramData.Hexagon.Block024.half0417Geometry, half0417, half0417Plan⟩,
  ⟨GramData.Hexagon.Block024.half0418, GramData.Hexagon.Block024.half0418Geometry, half0418, half0418Plan⟩,
  ⟨GramData.Hexagon.Block024.half0419, GramData.Hexagon.Block024.half0419Geometry, half0419, half0419Plan⟩,
  ⟨GramData.Hexagon.Block024.half0420, GramData.Hexagon.Block024.half0420Geometry, half0420, half0420Plan⟩,
  ⟨GramData.Hexagon.Block024.half0421, GramData.Hexagon.Block024.half0421Geometry, half0421, half0421Plan⟩,
  ⟨GramData.Hexagon.Block024.half0422, GramData.Hexagon.Block024.half0422Geometry, half0422, half0422Plan⟩,
  ⟨GramData.Hexagon.Block024.half0423, GramData.Hexagon.Block024.half0423Geometry, half0423, half0423Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0408_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0408, GramData.Hexagon.Block024.half0408Geometry, half0408, half0408Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0408_check : check GramData.Hexagon.Block024.half0408 GramData.Hexagon.Block024.half0408Geometry half0408 = true :=
  (Bool.and_eq_true_iff.mp half0408_checked).1
theorem half0408_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0408.rows
    GramData.Hexagon.Block024.half0408Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0408Plan = true :=
  (Bool.and_eq_true_iff.mp half0408_checked).2

private theorem half0409_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0409, GramData.Hexagon.Block024.half0409Geometry, half0409, half0409Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0409_check : check GramData.Hexagon.Block024.half0409 GramData.Hexagon.Block024.half0409Geometry half0409 = true :=
  (Bool.and_eq_true_iff.mp half0409_checked).1
theorem half0409_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0409.rows
    GramData.Hexagon.Block024.half0409Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0409Plan = true :=
  (Bool.and_eq_true_iff.mp half0409_checked).2

private theorem half0410_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0410, GramData.Hexagon.Block024.half0410Geometry, half0410, half0410Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0410_check : check GramData.Hexagon.Block024.half0410 GramData.Hexagon.Block024.half0410Geometry half0410 = true :=
  (Bool.and_eq_true_iff.mp half0410_checked).1
theorem half0410_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0410.rows
    GramData.Hexagon.Block024.half0410Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0410Plan = true :=
  (Bool.and_eq_true_iff.mp half0410_checked).2

private theorem half0411_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0411, GramData.Hexagon.Block024.half0411Geometry, half0411, half0411Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0411_check : check GramData.Hexagon.Block024.half0411 GramData.Hexagon.Block024.half0411Geometry half0411 = true :=
  (Bool.and_eq_true_iff.mp half0411_checked).1
theorem half0411_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0411.rows
    GramData.Hexagon.Block024.half0411Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0411Plan = true :=
  (Bool.and_eq_true_iff.mp half0411_checked).2

private theorem half0412_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0412, GramData.Hexagon.Block024.half0412Geometry, half0412, half0412Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0412_check : check GramData.Hexagon.Block024.half0412 GramData.Hexagon.Block024.half0412Geometry half0412 = true :=
  (Bool.and_eq_true_iff.mp half0412_checked).1
theorem half0412_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0412.rows
    GramData.Hexagon.Block024.half0412Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0412Plan = true :=
  (Bool.and_eq_true_iff.mp half0412_checked).2

private theorem half0413_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0413, GramData.Hexagon.Block024.half0413Geometry, half0413, half0413Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0413_check : check GramData.Hexagon.Block024.half0413 GramData.Hexagon.Block024.half0413Geometry half0413 = true :=
  (Bool.and_eq_true_iff.mp half0413_checked).1
theorem half0413_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0413.rows
    GramData.Hexagon.Block024.half0413Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0413Plan = true :=
  (Bool.and_eq_true_iff.mp half0413_checked).2

private theorem half0414_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0414, GramData.Hexagon.Block024.half0414Geometry, half0414, half0414Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0414_check : check GramData.Hexagon.Block024.half0414 GramData.Hexagon.Block024.half0414Geometry half0414 = true :=
  (Bool.and_eq_true_iff.mp half0414_checked).1
theorem half0414_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0414.rows
    GramData.Hexagon.Block024.half0414Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0414Plan = true :=
  (Bool.and_eq_true_iff.mp half0414_checked).2

private theorem half0415_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0415, GramData.Hexagon.Block024.half0415Geometry, half0415, half0415Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0415_check : check GramData.Hexagon.Block024.half0415 GramData.Hexagon.Block024.half0415Geometry half0415 = true :=
  (Bool.and_eq_true_iff.mp half0415_checked).1
theorem half0415_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0415.rows
    GramData.Hexagon.Block024.half0415Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0415Plan = true :=
  (Bool.and_eq_true_iff.mp half0415_checked).2

private theorem half0416_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0416, GramData.Hexagon.Block024.half0416Geometry, half0416, half0416Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0416_check : check GramData.Hexagon.Block024.half0416 GramData.Hexagon.Block024.half0416Geometry half0416 = true :=
  (Bool.and_eq_true_iff.mp half0416_checked).1
theorem half0416_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0416.rows
    GramData.Hexagon.Block024.half0416Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0416Plan = true :=
  (Bool.and_eq_true_iff.mp half0416_checked).2

private theorem half0417_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0417, GramData.Hexagon.Block024.half0417Geometry, half0417, half0417Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0417_check : check GramData.Hexagon.Block024.half0417 GramData.Hexagon.Block024.half0417Geometry half0417 = true :=
  (Bool.and_eq_true_iff.mp half0417_checked).1
theorem half0417_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0417.rows
    GramData.Hexagon.Block024.half0417Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0417Plan = true :=
  (Bool.and_eq_true_iff.mp half0417_checked).2

private theorem half0418_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0418, GramData.Hexagon.Block024.half0418Geometry, half0418, half0418Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0418_check : check GramData.Hexagon.Block024.half0418 GramData.Hexagon.Block024.half0418Geometry half0418 = true :=
  (Bool.and_eq_true_iff.mp half0418_checked).1
theorem half0418_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0418.rows
    GramData.Hexagon.Block024.half0418Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0418Plan = true :=
  (Bool.and_eq_true_iff.mp half0418_checked).2

private theorem half0419_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0419, GramData.Hexagon.Block024.half0419Geometry, half0419, half0419Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0419_check : check GramData.Hexagon.Block024.half0419 GramData.Hexagon.Block024.half0419Geometry half0419 = true :=
  (Bool.and_eq_true_iff.mp half0419_checked).1
theorem half0419_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0419.rows
    GramData.Hexagon.Block024.half0419Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0419Plan = true :=
  (Bool.and_eq_true_iff.mp half0419_checked).2

private theorem half0420_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0420, GramData.Hexagon.Block024.half0420Geometry, half0420, half0420Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0420_check : check GramData.Hexagon.Block024.half0420 GramData.Hexagon.Block024.half0420Geometry half0420 = true :=
  (Bool.and_eq_true_iff.mp half0420_checked).1
theorem half0420_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0420.rows
    GramData.Hexagon.Block024.half0420Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0420Plan = true :=
  (Bool.and_eq_true_iff.mp half0420_checked).2

private theorem half0421_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0421, GramData.Hexagon.Block024.half0421Geometry, half0421, half0421Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0421_check : check GramData.Hexagon.Block024.half0421 GramData.Hexagon.Block024.half0421Geometry half0421 = true :=
  (Bool.and_eq_true_iff.mp half0421_checked).1
theorem half0421_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0421.rows
    GramData.Hexagon.Block024.half0421Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0421Plan = true :=
  (Bool.and_eq_true_iff.mp half0421_checked).2

private theorem half0422_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0422, GramData.Hexagon.Block024.half0422Geometry, half0422, half0422Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0422_check : check GramData.Hexagon.Block024.half0422 GramData.Hexagon.Block024.half0422Geometry half0422 = true :=
  (Bool.and_eq_true_iff.mp half0422_checked).1
theorem half0422_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0422.rows
    GramData.Hexagon.Block024.half0422Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0422Plan = true :=
  (Bool.and_eq_true_iff.mp half0422_checked).2

private theorem half0423_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block024.half0423, GramData.Hexagon.Block024.half0423Geometry, half0423, half0423Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0423_check : check GramData.Hexagon.Block024.half0423 GramData.Hexagon.Block024.half0423Geometry half0423 = true :=
  (Bool.and_eq_true_iff.mp half0423_checked).1
theorem half0423_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block024.half0423.rows
    GramData.Hexagon.Block024.half0423Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0423Plan = true :=
  (Bool.and_eq_true_iff.mp half0423_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block024
