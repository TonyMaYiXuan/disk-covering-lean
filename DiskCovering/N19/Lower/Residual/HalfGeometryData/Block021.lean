module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block021
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block021
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block021
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0RyH3ULI5*U*grr8y8=5tGX1xVaURW,Q!C5001UH#)Pe*YKpN~FFrx3,4SoKMRar]YY[bf~TK7m+SU48eox_u2ciF$GZSx/jfT-^:hzfz&lUdCczv2-O$O5C]QIK+4vt%Kcyg*d4ivx%vQG:q0Mf()%[U6iDvUk#vcP51Z0XSePg&+eV3YJ!EfT$gah^G/XZ-zHrfGR!k.3K=-s4]f*3~=Yr02LAfsE[n2)DUC.4VKKZ94C_H1w;:=Bm=_1GFt#DCYNzLY?:~/]mo;n01MP7A:iIPos%fa:Fzx:9D~E+NA1Cr,c31W5WrOGfCfSV%R44ZJ66B_36TL%D/h$-A4O=~Fh)QXJ0L]_vd5.!rXdU+sp6AattJ:R!*[DHJO,=07z&+]"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0360 : Certificate := decoded.getD 0 defaultCertificate
def half0360Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0361 : Certificate := decoded.getD 1 defaultCertificate
def half0361Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0362 : Certificate := decoded.getD 2 defaultCertificate
def half0362Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0363 : Certificate := decoded.getD 3 defaultCertificate
def half0363Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0364 : Certificate := decoded.getD 4 defaultCertificate
def half0364Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0365 : Certificate := decoded.getD 5 defaultCertificate
def half0365Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0366 : Certificate := decoded.getD 6 defaultCertificate
def half0366Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0367 : Certificate := decoded.getD 7 defaultCertificate
def half0367Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0368 : Certificate := decoded.getD 8 defaultCertificate
def half0368Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0369 : Certificate := decoded.getD 9 defaultCertificate
def half0369Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0370 : Certificate := decoded.getD 10 defaultCertificate
def half0370Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0371 : Certificate := decoded.getD 11 defaultCertificate
def half0371Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0372 : Certificate := decoded.getD 12 defaultCertificate
def half0372Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0373 : Certificate := decoded.getD 13 defaultCertificate
def half0373Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0374 : Certificate := decoded.getD 14 defaultCertificate
def half0374Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0375 : Certificate := decoded.getD 15 defaultCertificate
def half0375Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block021.half0360, GramData.Hexagon.Block021.half0360Geometry, half0360, half0360Plan⟩,
  ⟨GramData.Hexagon.Block021.half0361, GramData.Hexagon.Block021.half0361Geometry, half0361, half0361Plan⟩,
  ⟨GramData.Hexagon.Block021.half0362, GramData.Hexagon.Block021.half0362Geometry, half0362, half0362Plan⟩,
  ⟨GramData.Hexagon.Block021.half0363, GramData.Hexagon.Block021.half0363Geometry, half0363, half0363Plan⟩,
  ⟨GramData.Hexagon.Block021.half0364, GramData.Hexagon.Block021.half0364Geometry, half0364, half0364Plan⟩,
  ⟨GramData.Hexagon.Block021.half0365, GramData.Hexagon.Block021.half0365Geometry, half0365, half0365Plan⟩,
  ⟨GramData.Hexagon.Block021.half0366, GramData.Hexagon.Block021.half0366Geometry, half0366, half0366Plan⟩,
  ⟨GramData.Hexagon.Block021.half0367, GramData.Hexagon.Block021.half0367Geometry, half0367, half0367Plan⟩,
  ⟨GramData.Hexagon.Block021.half0368, GramData.Hexagon.Block021.half0368Geometry, half0368, half0368Plan⟩,
  ⟨GramData.Hexagon.Block021.half0369, GramData.Hexagon.Block021.half0369Geometry, half0369, half0369Plan⟩,
  ⟨GramData.Hexagon.Block021.half0370, GramData.Hexagon.Block021.half0370Geometry, half0370, half0370Plan⟩,
  ⟨GramData.Hexagon.Block021.half0371, GramData.Hexagon.Block021.half0371Geometry, half0371, half0371Plan⟩,
  ⟨GramData.Hexagon.Block021.half0372, GramData.Hexagon.Block021.half0372Geometry, half0372, half0372Plan⟩,
  ⟨GramData.Hexagon.Block021.half0373, GramData.Hexagon.Block021.half0373Geometry, half0373, half0373Plan⟩,
  ⟨GramData.Hexagon.Block021.half0374, GramData.Hexagon.Block021.half0374Geometry, half0374, half0374Plan⟩,
  ⟨GramData.Hexagon.Block021.half0375, GramData.Hexagon.Block021.half0375Geometry, half0375, half0375Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0360_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0360, GramData.Hexagon.Block021.half0360Geometry, half0360, half0360Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0360_check : check GramData.Hexagon.Block021.half0360 GramData.Hexagon.Block021.half0360Geometry half0360 = true :=
  (Bool.and_eq_true_iff.mp half0360_checked).1
theorem half0360_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0360.rows
    GramData.Hexagon.Block021.half0360Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0360Plan = true :=
  (Bool.and_eq_true_iff.mp half0360_checked).2

private theorem half0361_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0361, GramData.Hexagon.Block021.half0361Geometry, half0361, half0361Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0361_check : check GramData.Hexagon.Block021.half0361 GramData.Hexagon.Block021.half0361Geometry half0361 = true :=
  (Bool.and_eq_true_iff.mp half0361_checked).1
theorem half0361_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0361.rows
    GramData.Hexagon.Block021.half0361Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0361Plan = true :=
  (Bool.and_eq_true_iff.mp half0361_checked).2

private theorem half0362_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0362, GramData.Hexagon.Block021.half0362Geometry, half0362, half0362Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0362_check : check GramData.Hexagon.Block021.half0362 GramData.Hexagon.Block021.half0362Geometry half0362 = true :=
  (Bool.and_eq_true_iff.mp half0362_checked).1
theorem half0362_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0362.rows
    GramData.Hexagon.Block021.half0362Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0362Plan = true :=
  (Bool.and_eq_true_iff.mp half0362_checked).2

private theorem half0363_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0363, GramData.Hexagon.Block021.half0363Geometry, half0363, half0363Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0363_check : check GramData.Hexagon.Block021.half0363 GramData.Hexagon.Block021.half0363Geometry half0363 = true :=
  (Bool.and_eq_true_iff.mp half0363_checked).1
theorem half0363_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0363.rows
    GramData.Hexagon.Block021.half0363Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0363Plan = true :=
  (Bool.and_eq_true_iff.mp half0363_checked).2

private theorem half0364_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0364, GramData.Hexagon.Block021.half0364Geometry, half0364, half0364Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0364_check : check GramData.Hexagon.Block021.half0364 GramData.Hexagon.Block021.half0364Geometry half0364 = true :=
  (Bool.and_eq_true_iff.mp half0364_checked).1
theorem half0364_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0364.rows
    GramData.Hexagon.Block021.half0364Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0364Plan = true :=
  (Bool.and_eq_true_iff.mp half0364_checked).2

private theorem half0365_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0365, GramData.Hexagon.Block021.half0365Geometry, half0365, half0365Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0365_check : check GramData.Hexagon.Block021.half0365 GramData.Hexagon.Block021.half0365Geometry half0365 = true :=
  (Bool.and_eq_true_iff.mp half0365_checked).1
theorem half0365_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0365.rows
    GramData.Hexagon.Block021.half0365Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0365Plan = true :=
  (Bool.and_eq_true_iff.mp half0365_checked).2

private theorem half0366_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0366, GramData.Hexagon.Block021.half0366Geometry, half0366, half0366Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0366_check : check GramData.Hexagon.Block021.half0366 GramData.Hexagon.Block021.half0366Geometry half0366 = true :=
  (Bool.and_eq_true_iff.mp half0366_checked).1
theorem half0366_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0366.rows
    GramData.Hexagon.Block021.half0366Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0366Plan = true :=
  (Bool.and_eq_true_iff.mp half0366_checked).2

private theorem half0367_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0367, GramData.Hexagon.Block021.half0367Geometry, half0367, half0367Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0367_check : check GramData.Hexagon.Block021.half0367 GramData.Hexagon.Block021.half0367Geometry half0367 = true :=
  (Bool.and_eq_true_iff.mp half0367_checked).1
theorem half0367_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0367.rows
    GramData.Hexagon.Block021.half0367Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0367Plan = true :=
  (Bool.and_eq_true_iff.mp half0367_checked).2

private theorem half0368_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0368, GramData.Hexagon.Block021.half0368Geometry, half0368, half0368Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0368_check : check GramData.Hexagon.Block021.half0368 GramData.Hexagon.Block021.half0368Geometry half0368 = true :=
  (Bool.and_eq_true_iff.mp half0368_checked).1
theorem half0368_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0368.rows
    GramData.Hexagon.Block021.half0368Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0368Plan = true :=
  (Bool.and_eq_true_iff.mp half0368_checked).2

private theorem half0369_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0369, GramData.Hexagon.Block021.half0369Geometry, half0369, half0369Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0369_check : check GramData.Hexagon.Block021.half0369 GramData.Hexagon.Block021.half0369Geometry half0369 = true :=
  (Bool.and_eq_true_iff.mp half0369_checked).1
theorem half0369_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0369.rows
    GramData.Hexagon.Block021.half0369Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0369Plan = true :=
  (Bool.and_eq_true_iff.mp half0369_checked).2

private theorem half0370_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0370, GramData.Hexagon.Block021.half0370Geometry, half0370, half0370Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0370_check : check GramData.Hexagon.Block021.half0370 GramData.Hexagon.Block021.half0370Geometry half0370 = true :=
  (Bool.and_eq_true_iff.mp half0370_checked).1
theorem half0370_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0370.rows
    GramData.Hexagon.Block021.half0370Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0370Plan = true :=
  (Bool.and_eq_true_iff.mp half0370_checked).2

private theorem half0371_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0371, GramData.Hexagon.Block021.half0371Geometry, half0371, half0371Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0371_check : check GramData.Hexagon.Block021.half0371 GramData.Hexagon.Block021.half0371Geometry half0371 = true :=
  (Bool.and_eq_true_iff.mp half0371_checked).1
theorem half0371_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0371.rows
    GramData.Hexagon.Block021.half0371Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0371Plan = true :=
  (Bool.and_eq_true_iff.mp half0371_checked).2

private theorem half0372_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0372, GramData.Hexagon.Block021.half0372Geometry, half0372, half0372Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0372_check : check GramData.Hexagon.Block021.half0372 GramData.Hexagon.Block021.half0372Geometry half0372 = true :=
  (Bool.and_eq_true_iff.mp half0372_checked).1
theorem half0372_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0372.rows
    GramData.Hexagon.Block021.half0372Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0372Plan = true :=
  (Bool.and_eq_true_iff.mp half0372_checked).2

private theorem half0373_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0373, GramData.Hexagon.Block021.half0373Geometry, half0373, half0373Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0373_check : check GramData.Hexagon.Block021.half0373 GramData.Hexagon.Block021.half0373Geometry half0373 = true :=
  (Bool.and_eq_true_iff.mp half0373_checked).1
theorem half0373_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0373.rows
    GramData.Hexagon.Block021.half0373Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0373Plan = true :=
  (Bool.and_eq_true_iff.mp half0373_checked).2

private theorem half0374_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0374, GramData.Hexagon.Block021.half0374Geometry, half0374, half0374Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0374_check : check GramData.Hexagon.Block021.half0374 GramData.Hexagon.Block021.half0374Geometry half0374 = true :=
  (Bool.and_eq_true_iff.mp half0374_checked).1
theorem half0374_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0374.rows
    GramData.Hexagon.Block021.half0374Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0374Plan = true :=
  (Bool.and_eq_true_iff.mp half0374_checked).2

private theorem half0375_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block021.half0375, GramData.Hexagon.Block021.half0375Geometry, half0375, half0375Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0375_check : check GramData.Hexagon.Block021.half0375 GramData.Hexagon.Block021.half0375Geometry half0375 = true :=
  (Bool.and_eq_true_iff.mp half0375_checked).1
theorem half0375_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block021.half0375.rows
    GramData.Hexagon.Block021.half0375Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0375Plan = true :=
  (Bool.and_eq_true_iff.mp half0375_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block021
