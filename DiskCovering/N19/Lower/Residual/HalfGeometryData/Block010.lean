module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block010
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block010
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block010
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx92*!0Ry7^TQUEkVm:)0(yNTJ7XJpBATt~8H:Sl8705A4$Wsgp]rXdU+Y(@KL#52E3nucF/lP+I/mc7yymJS86RPX=N01*/avwu;~HIxA^e?8J2fmOf&Q)5&+@,C@!#(tFNMqS~%PRO1EAQ21&0Z=Rfhzfzw&.UWOR,Ljk$O5PI$uI)A0tshiA:iJ+os%fa:Fzx:IRf4mAGZc:c]JgbM*@2_02K%vAb@YH0IBo]C@x4wpc5eiG]hl-?y[UhYfQzhSBwy3o&YLP0,[[,83!dWY/pUWm;D,^sO7c_x_k;mn[7AXk?5NB05W&du6HJdAOSd@*$ZF-5EU$_NPwsvNj03&EB+w]SpZc2:.T_om+ifB7eGNFgS8,mdnf~4?glI5D=,,#uK[qLk,)6&@TR7phzgL)us~D_0I8"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0178 : Certificate := decoded.getD 0 defaultCertificate
def half0178Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0179 : Certificate := decoded.getD 1 defaultCertificate
def half0179Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0180 : Certificate := decoded.getD 2 defaultCertificate
def half0180Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0181 : Certificate := decoded.getD 3 defaultCertificate
def half0181Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0182 : Certificate := decoded.getD 4 defaultCertificate
def half0182Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0183 : Certificate := decoded.getD 5 defaultCertificate
def half0183Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0184 : Certificate := decoded.getD 6 defaultCertificate
def half0184Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0185 : Certificate := decoded.getD 7 defaultCertificate
def half0185Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0186 : Certificate := decoded.getD 8 defaultCertificate
def half0186Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0187 : Certificate := decoded.getD 9 defaultCertificate
def half0187Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0188 : Certificate := decoded.getD 10 defaultCertificate
def half0188Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0189 : Certificate := decoded.getD 11 defaultCertificate
def half0189Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0190 : Certificate := decoded.getD 12 defaultCertificate
def half0190Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0191 : Certificate := decoded.getD 13 defaultCertificate
def half0191Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0192 : Certificate := decoded.getD 14 defaultCertificate
def half0192Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0193 : Certificate := decoded.getD 15 defaultCertificate
def half0193Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block010.half0178, GramData.Hexagon.Block010.half0178Geometry, half0178, half0178Plan⟩,
  ⟨GramData.Hexagon.Block010.half0179, GramData.Hexagon.Block010.half0179Geometry, half0179, half0179Plan⟩,
  ⟨GramData.Hexagon.Block010.half0180, GramData.Hexagon.Block010.half0180Geometry, half0180, half0180Plan⟩,
  ⟨GramData.Hexagon.Block010.half0181, GramData.Hexagon.Block010.half0181Geometry, half0181, half0181Plan⟩,
  ⟨GramData.Hexagon.Block010.half0182, GramData.Hexagon.Block010.half0182Geometry, half0182, half0182Plan⟩,
  ⟨GramData.Hexagon.Block010.half0183, GramData.Hexagon.Block010.half0183Geometry, half0183, half0183Plan⟩,
  ⟨GramData.Hexagon.Block010.half0184, GramData.Hexagon.Block010.half0184Geometry, half0184, half0184Plan⟩,
  ⟨GramData.Hexagon.Block010.half0185, GramData.Hexagon.Block010.half0185Geometry, half0185, half0185Plan⟩,
  ⟨GramData.Hexagon.Block010.half0186, GramData.Hexagon.Block010.half0186Geometry, half0186, half0186Plan⟩,
  ⟨GramData.Hexagon.Block010.half0187, GramData.Hexagon.Block010.half0187Geometry, half0187, half0187Plan⟩,
  ⟨GramData.Hexagon.Block010.half0188, GramData.Hexagon.Block010.half0188Geometry, half0188, half0188Plan⟩,
  ⟨GramData.Hexagon.Block010.half0189, GramData.Hexagon.Block010.half0189Geometry, half0189, half0189Plan⟩,
  ⟨GramData.Hexagon.Block010.half0190, GramData.Hexagon.Block010.half0190Geometry, half0190, half0190Plan⟩,
  ⟨GramData.Hexagon.Block010.half0191, GramData.Hexagon.Block010.half0191Geometry, half0191, half0191Plan⟩,
  ⟨GramData.Hexagon.Block010.half0192, GramData.Hexagon.Block010.half0192Geometry, half0192, half0192Plan⟩,
  ⟨GramData.Hexagon.Block010.half0193, GramData.Hexagon.Block010.half0193Geometry, half0193, half0193Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0178_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0178, GramData.Hexagon.Block010.half0178Geometry, half0178, half0178Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0178_check : check GramData.Hexagon.Block010.half0178 GramData.Hexagon.Block010.half0178Geometry half0178 = true :=
  (Bool.and_eq_true_iff.mp half0178_checked).1
theorem half0178_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0178.rows
    GramData.Hexagon.Block010.half0178Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0178Plan = true :=
  (Bool.and_eq_true_iff.mp half0178_checked).2

private theorem half0179_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0179, GramData.Hexagon.Block010.half0179Geometry, half0179, half0179Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0179_check : check GramData.Hexagon.Block010.half0179 GramData.Hexagon.Block010.half0179Geometry half0179 = true :=
  (Bool.and_eq_true_iff.mp half0179_checked).1
theorem half0179_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0179.rows
    GramData.Hexagon.Block010.half0179Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0179Plan = true :=
  (Bool.and_eq_true_iff.mp half0179_checked).2

private theorem half0180_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0180, GramData.Hexagon.Block010.half0180Geometry, half0180, half0180Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0180_check : check GramData.Hexagon.Block010.half0180 GramData.Hexagon.Block010.half0180Geometry half0180 = true :=
  (Bool.and_eq_true_iff.mp half0180_checked).1
theorem half0180_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0180.rows
    GramData.Hexagon.Block010.half0180Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0180Plan = true :=
  (Bool.and_eq_true_iff.mp half0180_checked).2

private theorem half0181_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0181, GramData.Hexagon.Block010.half0181Geometry, half0181, half0181Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0181_check : check GramData.Hexagon.Block010.half0181 GramData.Hexagon.Block010.half0181Geometry half0181 = true :=
  (Bool.and_eq_true_iff.mp half0181_checked).1
theorem half0181_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0181.rows
    GramData.Hexagon.Block010.half0181Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0181Plan = true :=
  (Bool.and_eq_true_iff.mp half0181_checked).2

private theorem half0182_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0182, GramData.Hexagon.Block010.half0182Geometry, half0182, half0182Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0182_check : check GramData.Hexagon.Block010.half0182 GramData.Hexagon.Block010.half0182Geometry half0182 = true :=
  (Bool.and_eq_true_iff.mp half0182_checked).1
theorem half0182_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0182.rows
    GramData.Hexagon.Block010.half0182Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0182Plan = true :=
  (Bool.and_eq_true_iff.mp half0182_checked).2

private theorem half0183_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0183, GramData.Hexagon.Block010.half0183Geometry, half0183, half0183Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0183_check : check GramData.Hexagon.Block010.half0183 GramData.Hexagon.Block010.half0183Geometry half0183 = true :=
  (Bool.and_eq_true_iff.mp half0183_checked).1
theorem half0183_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0183.rows
    GramData.Hexagon.Block010.half0183Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0183Plan = true :=
  (Bool.and_eq_true_iff.mp half0183_checked).2

private theorem half0184_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0184, GramData.Hexagon.Block010.half0184Geometry, half0184, half0184Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0184_check : check GramData.Hexagon.Block010.half0184 GramData.Hexagon.Block010.half0184Geometry half0184 = true :=
  (Bool.and_eq_true_iff.mp half0184_checked).1
theorem half0184_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0184.rows
    GramData.Hexagon.Block010.half0184Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0184Plan = true :=
  (Bool.and_eq_true_iff.mp half0184_checked).2

private theorem half0185_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0185, GramData.Hexagon.Block010.half0185Geometry, half0185, half0185Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0185_check : check GramData.Hexagon.Block010.half0185 GramData.Hexagon.Block010.half0185Geometry half0185 = true :=
  (Bool.and_eq_true_iff.mp half0185_checked).1
theorem half0185_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0185.rows
    GramData.Hexagon.Block010.half0185Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0185Plan = true :=
  (Bool.and_eq_true_iff.mp half0185_checked).2

private theorem half0186_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0186, GramData.Hexagon.Block010.half0186Geometry, half0186, half0186Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0186_check : check GramData.Hexagon.Block010.half0186 GramData.Hexagon.Block010.half0186Geometry half0186 = true :=
  (Bool.and_eq_true_iff.mp half0186_checked).1
theorem half0186_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0186.rows
    GramData.Hexagon.Block010.half0186Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0186Plan = true :=
  (Bool.and_eq_true_iff.mp half0186_checked).2

private theorem half0187_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0187, GramData.Hexagon.Block010.half0187Geometry, half0187, half0187Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0187_check : check GramData.Hexagon.Block010.half0187 GramData.Hexagon.Block010.half0187Geometry half0187 = true :=
  (Bool.and_eq_true_iff.mp half0187_checked).1
theorem half0187_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0187.rows
    GramData.Hexagon.Block010.half0187Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0187Plan = true :=
  (Bool.and_eq_true_iff.mp half0187_checked).2

private theorem half0188_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0188, GramData.Hexagon.Block010.half0188Geometry, half0188, half0188Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0188_check : check GramData.Hexagon.Block010.half0188 GramData.Hexagon.Block010.half0188Geometry half0188 = true :=
  (Bool.and_eq_true_iff.mp half0188_checked).1
theorem half0188_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0188.rows
    GramData.Hexagon.Block010.half0188Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0188Plan = true :=
  (Bool.and_eq_true_iff.mp half0188_checked).2

private theorem half0189_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0189, GramData.Hexagon.Block010.half0189Geometry, half0189, half0189Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0189_check : check GramData.Hexagon.Block010.half0189 GramData.Hexagon.Block010.half0189Geometry half0189 = true :=
  (Bool.and_eq_true_iff.mp half0189_checked).1
theorem half0189_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0189.rows
    GramData.Hexagon.Block010.half0189Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0189Plan = true :=
  (Bool.and_eq_true_iff.mp half0189_checked).2

private theorem half0190_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0190, GramData.Hexagon.Block010.half0190Geometry, half0190, half0190Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0190_check : check GramData.Hexagon.Block010.half0190 GramData.Hexagon.Block010.half0190Geometry half0190 = true :=
  (Bool.and_eq_true_iff.mp half0190_checked).1
theorem half0190_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0190.rows
    GramData.Hexagon.Block010.half0190Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0190Plan = true :=
  (Bool.and_eq_true_iff.mp half0190_checked).2

private theorem half0191_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0191, GramData.Hexagon.Block010.half0191Geometry, half0191, half0191Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0191_check : check GramData.Hexagon.Block010.half0191 GramData.Hexagon.Block010.half0191Geometry half0191 = true :=
  (Bool.and_eq_true_iff.mp half0191_checked).1
theorem half0191_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0191.rows
    GramData.Hexagon.Block010.half0191Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0191Plan = true :=
  (Bool.and_eq_true_iff.mp half0191_checked).2

private theorem half0192_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0192, GramData.Hexagon.Block010.half0192Geometry, half0192, half0192Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0192_check : check GramData.Hexagon.Block010.half0192 GramData.Hexagon.Block010.half0192Geometry half0192 = true :=
  (Bool.and_eq_true_iff.mp half0192_checked).1
theorem half0192_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0192.rows
    GramData.Hexagon.Block010.half0192Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0192Plan = true :=
  (Bool.and_eq_true_iff.mp half0192_checked).2

private theorem half0193_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block010.half0193, GramData.Hexagon.Block010.half0193Geometry, half0193, half0193Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0193_check : check GramData.Hexagon.Block010.half0193 GramData.Hexagon.Block010.half0193Geometry half0193 = true :=
  (Bool.and_eq_true_iff.mp half0193_checked).1
theorem half0193_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block010.half0193.rows
    GramData.Hexagon.Block010.half0193Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0193Plan = true :=
  (Bool.and_eq_true_iff.mp half0193_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block010
