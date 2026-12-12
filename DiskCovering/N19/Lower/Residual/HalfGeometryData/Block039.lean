module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block039
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block039
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block039
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨67, r"0RdA(0^Ed-A0HkaB4!]T24esK+dGdyLSnZvY*CuHjoQ%JuZa]w&3FJC4e#Jqmf@6Os=cwJx7Uig?19eMrtrm:/;cpkz@z1aAR@X;UlJ&cYyb/Yx,(Y=RvU-4TNu#+@u~,2Dt]Ei0bt"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0648 : Certificate := decoded.getD 0 defaultCertificate
def half0648Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0649 : Certificate := decoded.getD 1 defaultCertificate
def half0649Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0650 : Certificate := decoded.getD 2 defaultCertificate
def half0650Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block039.half0648, GramData.Hexagon.Block039.half0648Geometry, half0648, half0648Plan⟩,
  ⟨GramData.Hexagon.Block039.half0649, GramData.Hexagon.Block039.half0649Geometry, half0649, half0649Plan⟩,
  ⟨GramData.Hexagon.Block039.half0650, GramData.Hexagon.Block039.half0650Geometry, half0650, half0650Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0648_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block039.half0648, GramData.Hexagon.Block039.half0648Geometry, half0648, half0648Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0648_check : check GramData.Hexagon.Block039.half0648 GramData.Hexagon.Block039.half0648Geometry half0648 = true :=
  (Bool.and_eq_true_iff.mp half0648_checked).1
theorem half0648_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block039.half0648.rows
    GramData.Hexagon.Block039.half0648Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0648Plan = true :=
  (Bool.and_eq_true_iff.mp half0648_checked).2

private theorem half0649_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block039.half0649, GramData.Hexagon.Block039.half0649Geometry, half0649, half0649Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0649_check : check GramData.Hexagon.Block039.half0649 GramData.Hexagon.Block039.half0649Geometry half0649 = true :=
  (Bool.and_eq_true_iff.mp half0649_checked).1
theorem half0649_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block039.half0649.rows
    GramData.Hexagon.Block039.half0649Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0649Plan = true :=
  (Bool.and_eq_true_iff.mp half0649_checked).2

private theorem half0650_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block039.half0650, GramData.Hexagon.Block039.half0650Geometry, half0650, half0650Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0650_check : check GramData.Hexagon.Block039.half0650 GramData.Hexagon.Block039.half0650Geometry half0650 = true :=
  (Bool.and_eq_true_iff.mp half0650_checked).1
theorem half0650_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block039.half0650.rows
    GramData.Hexagon.Block039.half0650Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0650Plan = true :=
  (Bool.and_eq_true_iff.mp half0650_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block039
