module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block002
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block002
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block002
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UK_4S2iCWLI5-FFh4K]cCI7YoBEmQ$T/yMWGTz20]?nJQOjq5,BSlyvN!B[i*Oj58A+@:xUcwx@efSua4oJ]!~]&RSy]3WWuyQi3YKr[;5z%nqe,Rr,x+%=GVi4$cP51Z0a#!v6=UVzPyti0cC.EG5,5es:4GU/AwVu**p4vktuytD5RUU0L6oV0bFJ:#013qfQ5ygm0aCsshzfzxdcW?2&rAem$O5O=C!J/pA^Okb?aK(V;LJ^6b/tvT(TvRf-kR~?t:@s$a4S1_fouR^1xQecASwq$6+Hq72q44&o*f[X9q7~Ossb;V.O5xwPB1~2p#x^=6$79G,$[2#2f)jg1y7-dIS4VZ=l]Qjt5X6DR7;mn05N"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0038 : Certificate := decoded.getD 0 defaultCertificate
def half0038Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0039 : Certificate := decoded.getD 1 defaultCertificate
def half0039Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0040 : Certificate := decoded.getD 2 defaultCertificate
def half0040Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0041 : Certificate := decoded.getD 3 defaultCertificate
def half0041Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0045 : Certificate := decoded.getD 4 defaultCertificate
def half0045Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0046 : Certificate := decoded.getD 5 defaultCertificate
def half0046Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0047 : Certificate := decoded.getD 6 defaultCertificate
def half0047Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0048 : Certificate := decoded.getD 7 defaultCertificate
def half0048Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0049 : Certificate := decoded.getD 8 defaultCertificate
def half0049Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0050 : Certificate := decoded.getD 9 defaultCertificate
def half0050Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0051 : Certificate := decoded.getD 10 defaultCertificate
def half0051Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0052 : Certificate := decoded.getD 11 defaultCertificate
def half0052Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0053 : Certificate := decoded.getD 12 defaultCertificate
def half0053Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0054 : Certificate := decoded.getD 13 defaultCertificate
def half0054Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0055 : Certificate := decoded.getD 14 defaultCertificate
def half0055Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0056 : Certificate := decoded.getD 15 defaultCertificate
def half0056Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block002.half0038, GramData.Hexagon.Block002.half0038Geometry, half0038, half0038Plan⟩,
  ⟨GramData.Hexagon.Block002.half0039, GramData.Hexagon.Block002.half0039Geometry, half0039, half0039Plan⟩,
  ⟨GramData.Hexagon.Block002.half0040, GramData.Hexagon.Block002.half0040Geometry, half0040, half0040Plan⟩,
  ⟨GramData.Hexagon.Block002.half0041, GramData.Hexagon.Block002.half0041Geometry, half0041, half0041Plan⟩,
  ⟨GramData.Hexagon.Block002.half0045, GramData.Hexagon.Block002.half0045Geometry, half0045, half0045Plan⟩,
  ⟨GramData.Hexagon.Block002.half0046, GramData.Hexagon.Block002.half0046Geometry, half0046, half0046Plan⟩,
  ⟨GramData.Hexagon.Block002.half0047, GramData.Hexagon.Block002.half0047Geometry, half0047, half0047Plan⟩,
  ⟨GramData.Hexagon.Block002.half0048, GramData.Hexagon.Block002.half0048Geometry, half0048, half0048Plan⟩,
  ⟨GramData.Hexagon.Block002.half0049, GramData.Hexagon.Block002.half0049Geometry, half0049, half0049Plan⟩,
  ⟨GramData.Hexagon.Block002.half0050, GramData.Hexagon.Block002.half0050Geometry, half0050, half0050Plan⟩,
  ⟨GramData.Hexagon.Block002.half0051, GramData.Hexagon.Block002.half0051Geometry, half0051, half0051Plan⟩,
  ⟨GramData.Hexagon.Block002.half0052, GramData.Hexagon.Block002.half0052Geometry, half0052, half0052Plan⟩,
  ⟨GramData.Hexagon.Block002.half0053, GramData.Hexagon.Block002.half0053Geometry, half0053, half0053Plan⟩,
  ⟨GramData.Hexagon.Block002.half0054, GramData.Hexagon.Block002.half0054Geometry, half0054, half0054Plan⟩,
  ⟨GramData.Hexagon.Block002.half0055, GramData.Hexagon.Block002.half0055Geometry, half0055, half0055Plan⟩,
  ⟨GramData.Hexagon.Block002.half0056, GramData.Hexagon.Block002.half0056Geometry, half0056, half0056Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0038_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0038, GramData.Hexagon.Block002.half0038Geometry, half0038, half0038Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0038_check : check GramData.Hexagon.Block002.half0038 GramData.Hexagon.Block002.half0038Geometry half0038 = true :=
  (Bool.and_eq_true_iff.mp half0038_checked).1
theorem half0038_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0038.rows
    GramData.Hexagon.Block002.half0038Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0038Plan = true :=
  (Bool.and_eq_true_iff.mp half0038_checked).2

private theorem half0039_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0039, GramData.Hexagon.Block002.half0039Geometry, half0039, half0039Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0039_check : check GramData.Hexagon.Block002.half0039 GramData.Hexagon.Block002.half0039Geometry half0039 = true :=
  (Bool.and_eq_true_iff.mp half0039_checked).1
theorem half0039_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0039.rows
    GramData.Hexagon.Block002.half0039Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0039Plan = true :=
  (Bool.and_eq_true_iff.mp half0039_checked).2

private theorem half0040_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0040, GramData.Hexagon.Block002.half0040Geometry, half0040, half0040Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0040_check : check GramData.Hexagon.Block002.half0040 GramData.Hexagon.Block002.half0040Geometry half0040 = true :=
  (Bool.and_eq_true_iff.mp half0040_checked).1
theorem half0040_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0040.rows
    GramData.Hexagon.Block002.half0040Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0040Plan = true :=
  (Bool.and_eq_true_iff.mp half0040_checked).2

private theorem half0041_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0041, GramData.Hexagon.Block002.half0041Geometry, half0041, half0041Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0041_check : check GramData.Hexagon.Block002.half0041 GramData.Hexagon.Block002.half0041Geometry half0041 = true :=
  (Bool.and_eq_true_iff.mp half0041_checked).1
theorem half0041_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0041.rows
    GramData.Hexagon.Block002.half0041Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0041Plan = true :=
  (Bool.and_eq_true_iff.mp half0041_checked).2

private theorem half0045_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0045, GramData.Hexagon.Block002.half0045Geometry, half0045, half0045Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0045_check : check GramData.Hexagon.Block002.half0045 GramData.Hexagon.Block002.half0045Geometry half0045 = true :=
  (Bool.and_eq_true_iff.mp half0045_checked).1
theorem half0045_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0045.rows
    GramData.Hexagon.Block002.half0045Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0045Plan = true :=
  (Bool.and_eq_true_iff.mp half0045_checked).2

private theorem half0046_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0046, GramData.Hexagon.Block002.half0046Geometry, half0046, half0046Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0046_check : check GramData.Hexagon.Block002.half0046 GramData.Hexagon.Block002.half0046Geometry half0046 = true :=
  (Bool.and_eq_true_iff.mp half0046_checked).1
theorem half0046_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0046.rows
    GramData.Hexagon.Block002.half0046Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0046Plan = true :=
  (Bool.and_eq_true_iff.mp half0046_checked).2

private theorem half0047_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0047, GramData.Hexagon.Block002.half0047Geometry, half0047, half0047Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0047_check : check GramData.Hexagon.Block002.half0047 GramData.Hexagon.Block002.half0047Geometry half0047 = true :=
  (Bool.and_eq_true_iff.mp half0047_checked).1
theorem half0047_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0047.rows
    GramData.Hexagon.Block002.half0047Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0047Plan = true :=
  (Bool.and_eq_true_iff.mp half0047_checked).2

private theorem half0048_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0048, GramData.Hexagon.Block002.half0048Geometry, half0048, half0048Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0048_check : check GramData.Hexagon.Block002.half0048 GramData.Hexagon.Block002.half0048Geometry half0048 = true :=
  (Bool.and_eq_true_iff.mp half0048_checked).1
theorem half0048_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0048.rows
    GramData.Hexagon.Block002.half0048Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0048Plan = true :=
  (Bool.and_eq_true_iff.mp half0048_checked).2

private theorem half0049_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0049, GramData.Hexagon.Block002.half0049Geometry, half0049, half0049Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0049_check : check GramData.Hexagon.Block002.half0049 GramData.Hexagon.Block002.half0049Geometry half0049 = true :=
  (Bool.and_eq_true_iff.mp half0049_checked).1
theorem half0049_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0049.rows
    GramData.Hexagon.Block002.half0049Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0049Plan = true :=
  (Bool.and_eq_true_iff.mp half0049_checked).2

private theorem half0050_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0050, GramData.Hexagon.Block002.half0050Geometry, half0050, half0050Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0050_check : check GramData.Hexagon.Block002.half0050 GramData.Hexagon.Block002.half0050Geometry half0050 = true :=
  (Bool.and_eq_true_iff.mp half0050_checked).1
theorem half0050_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0050.rows
    GramData.Hexagon.Block002.half0050Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0050Plan = true :=
  (Bool.and_eq_true_iff.mp half0050_checked).2

private theorem half0051_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0051, GramData.Hexagon.Block002.half0051Geometry, half0051, half0051Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0051_check : check GramData.Hexagon.Block002.half0051 GramData.Hexagon.Block002.half0051Geometry half0051 = true :=
  (Bool.and_eq_true_iff.mp half0051_checked).1
theorem half0051_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0051.rows
    GramData.Hexagon.Block002.half0051Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0051Plan = true :=
  (Bool.and_eq_true_iff.mp half0051_checked).2

private theorem half0052_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0052, GramData.Hexagon.Block002.half0052Geometry, half0052, half0052Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0052_check : check GramData.Hexagon.Block002.half0052 GramData.Hexagon.Block002.half0052Geometry half0052 = true :=
  (Bool.and_eq_true_iff.mp half0052_checked).1
theorem half0052_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0052.rows
    GramData.Hexagon.Block002.half0052Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0052Plan = true :=
  (Bool.and_eq_true_iff.mp half0052_checked).2

private theorem half0053_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0053, GramData.Hexagon.Block002.half0053Geometry, half0053, half0053Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0053_check : check GramData.Hexagon.Block002.half0053 GramData.Hexagon.Block002.half0053Geometry half0053 = true :=
  (Bool.and_eq_true_iff.mp half0053_checked).1
theorem half0053_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0053.rows
    GramData.Hexagon.Block002.half0053Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0053Plan = true :=
  (Bool.and_eq_true_iff.mp half0053_checked).2

private theorem half0054_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0054, GramData.Hexagon.Block002.half0054Geometry, half0054, half0054Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0054_check : check GramData.Hexagon.Block002.half0054 GramData.Hexagon.Block002.half0054Geometry half0054 = true :=
  (Bool.and_eq_true_iff.mp half0054_checked).1
theorem half0054_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0054.rows
    GramData.Hexagon.Block002.half0054Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0054Plan = true :=
  (Bool.and_eq_true_iff.mp half0054_checked).2

private theorem half0055_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0055, GramData.Hexagon.Block002.half0055Geometry, half0055, half0055Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0055_check : check GramData.Hexagon.Block002.half0055 GramData.Hexagon.Block002.half0055Geometry half0055 = true :=
  (Bool.and_eq_true_iff.mp half0055_checked).1
theorem half0055_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0055.rows
    GramData.Hexagon.Block002.half0055Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0055Plan = true :=
  (Bool.and_eq_true_iff.mp half0055_checked).2

private theorem half0056_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block002.half0056, GramData.Hexagon.Block002.half0056Geometry, half0056, half0056Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0056_check : check GramData.Hexagon.Block002.half0056 GramData.Hexagon.Block002.half0056Geometry half0056 = true :=
  (Bool.and_eq_true_iff.mp half0056_checked).1
theorem half0056_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block002.half0056.rows
    GramData.Hexagon.Block002.half0056Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0056Plan = true :=
  (Bool.and_eq_true_iff.mp half0056_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block002
