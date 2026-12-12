module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block022
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block022
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block022
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0s#Wy92*!0Ml~NDLI5-0m:)m_yNTJ7&dHMOxQ_GY:Sv^e05A4$vd5./OhOtPr-1IpX)wXQOhYq[:8NG*Su*AK8Ef4k8DQXB0-:QGumFgd%FX:u+_2P81O4JZ;gdH!]Y^y,plX[UC@hc$hVLG^cnukMFcmu=0.eHY4ZsCL1k6BGk(Pi:ucEZ/3gaLOJ0;k:c~B5bjl740tJ&EyyADGvNA1Cr,c2_V5x_hKzy(4F5I^H704ll!iV#7FxCF:RG]hmHi)&(Q=It0HE5,-is]j/!0H__]taKQpMXJSO6;Au&02LAgsE[.^NA%19w~k$b2&6LoAVP,bU7=]5B,.zhEgYPN*XW*NQIxGPbGEz%013qfZSw#bfT-^:hzfzYlUdCazv2*N0Kin="⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0376 : Certificate := decoded.getD 0 defaultCertificate
def half0376Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0377 : Certificate := decoded.getD 1 defaultCertificate
def half0377Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0378 : Certificate := decoded.getD 2 defaultCertificate
def half0378Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0379 : Certificate := decoded.getD 3 defaultCertificate
def half0379Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0380 : Certificate := decoded.getD 4 defaultCertificate
def half0380Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0381 : Certificate := decoded.getD 5 defaultCertificate
def half0381Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0382 : Certificate := decoded.getD 6 defaultCertificate
def half0382Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0383 : Certificate := decoded.getD 7 defaultCertificate
def half0383Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0384 : Certificate := decoded.getD 8 defaultCertificate
def half0384Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0385 : Certificate := decoded.getD 9 defaultCertificate
def half0385Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0386 : Certificate := decoded.getD 10 defaultCertificate
def half0386Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0387 : Certificate := decoded.getD 11 defaultCertificate
def half0387Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0388 : Certificate := decoded.getD 12 defaultCertificate
def half0388Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0389 : Certificate := decoded.getD 13 defaultCertificate
def half0389Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0390 : Certificate := decoded.getD 14 defaultCertificate
def half0390Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0391 : Certificate := decoded.getD 15 defaultCertificate
def half0391Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block022.half0376, GramData.Hexagon.Block022.half0376Geometry, half0376, half0376Plan⟩,
  ⟨GramData.Hexagon.Block022.half0377, GramData.Hexagon.Block022.half0377Geometry, half0377, half0377Plan⟩,
  ⟨GramData.Hexagon.Block022.half0378, GramData.Hexagon.Block022.half0378Geometry, half0378, half0378Plan⟩,
  ⟨GramData.Hexagon.Block022.half0379, GramData.Hexagon.Block022.half0379Geometry, half0379, half0379Plan⟩,
  ⟨GramData.Hexagon.Block022.half0380, GramData.Hexagon.Block022.half0380Geometry, half0380, half0380Plan⟩,
  ⟨GramData.Hexagon.Block022.half0381, GramData.Hexagon.Block022.half0381Geometry, half0381, half0381Plan⟩,
  ⟨GramData.Hexagon.Block022.half0382, GramData.Hexagon.Block022.half0382Geometry, half0382, half0382Plan⟩,
  ⟨GramData.Hexagon.Block022.half0383, GramData.Hexagon.Block022.half0383Geometry, half0383, half0383Plan⟩,
  ⟨GramData.Hexagon.Block022.half0384, GramData.Hexagon.Block022.half0384Geometry, half0384, half0384Plan⟩,
  ⟨GramData.Hexagon.Block022.half0385, GramData.Hexagon.Block022.half0385Geometry, half0385, half0385Plan⟩,
  ⟨GramData.Hexagon.Block022.half0386, GramData.Hexagon.Block022.half0386Geometry, half0386, half0386Plan⟩,
  ⟨GramData.Hexagon.Block022.half0387, GramData.Hexagon.Block022.half0387Geometry, half0387, half0387Plan⟩,
  ⟨GramData.Hexagon.Block022.half0388, GramData.Hexagon.Block022.half0388Geometry, half0388, half0388Plan⟩,
  ⟨GramData.Hexagon.Block022.half0389, GramData.Hexagon.Block022.half0389Geometry, half0389, half0389Plan⟩,
  ⟨GramData.Hexagon.Block022.half0390, GramData.Hexagon.Block022.half0390Geometry, half0390, half0390Plan⟩,
  ⟨GramData.Hexagon.Block022.half0391, GramData.Hexagon.Block022.half0391Geometry, half0391, half0391Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0376_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0376, GramData.Hexagon.Block022.half0376Geometry, half0376, half0376Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0376_check : check GramData.Hexagon.Block022.half0376 GramData.Hexagon.Block022.half0376Geometry half0376 = true :=
  (Bool.and_eq_true_iff.mp half0376_checked).1
theorem half0376_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0376.rows
    GramData.Hexagon.Block022.half0376Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0376Plan = true :=
  (Bool.and_eq_true_iff.mp half0376_checked).2

private theorem half0377_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0377, GramData.Hexagon.Block022.half0377Geometry, half0377, half0377Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0377_check : check GramData.Hexagon.Block022.half0377 GramData.Hexagon.Block022.half0377Geometry half0377 = true :=
  (Bool.and_eq_true_iff.mp half0377_checked).1
theorem half0377_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0377.rows
    GramData.Hexagon.Block022.half0377Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0377Plan = true :=
  (Bool.and_eq_true_iff.mp half0377_checked).2

private theorem half0378_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0378, GramData.Hexagon.Block022.half0378Geometry, half0378, half0378Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0378_check : check GramData.Hexagon.Block022.half0378 GramData.Hexagon.Block022.half0378Geometry half0378 = true :=
  (Bool.and_eq_true_iff.mp half0378_checked).1
theorem half0378_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0378.rows
    GramData.Hexagon.Block022.half0378Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0378Plan = true :=
  (Bool.and_eq_true_iff.mp half0378_checked).2

private theorem half0379_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0379, GramData.Hexagon.Block022.half0379Geometry, half0379, half0379Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0379_check : check GramData.Hexagon.Block022.half0379 GramData.Hexagon.Block022.half0379Geometry half0379 = true :=
  (Bool.and_eq_true_iff.mp half0379_checked).1
theorem half0379_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0379.rows
    GramData.Hexagon.Block022.half0379Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0379Plan = true :=
  (Bool.and_eq_true_iff.mp half0379_checked).2

private theorem half0380_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0380, GramData.Hexagon.Block022.half0380Geometry, half0380, half0380Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0380_check : check GramData.Hexagon.Block022.half0380 GramData.Hexagon.Block022.half0380Geometry half0380 = true :=
  (Bool.and_eq_true_iff.mp half0380_checked).1
theorem half0380_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0380.rows
    GramData.Hexagon.Block022.half0380Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0380Plan = true :=
  (Bool.and_eq_true_iff.mp half0380_checked).2

private theorem half0381_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0381, GramData.Hexagon.Block022.half0381Geometry, half0381, half0381Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0381_check : check GramData.Hexagon.Block022.half0381 GramData.Hexagon.Block022.half0381Geometry half0381 = true :=
  (Bool.and_eq_true_iff.mp half0381_checked).1
theorem half0381_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0381.rows
    GramData.Hexagon.Block022.half0381Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0381Plan = true :=
  (Bool.and_eq_true_iff.mp half0381_checked).2

private theorem half0382_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0382, GramData.Hexagon.Block022.half0382Geometry, half0382, half0382Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0382_check : check GramData.Hexagon.Block022.half0382 GramData.Hexagon.Block022.half0382Geometry half0382 = true :=
  (Bool.and_eq_true_iff.mp half0382_checked).1
theorem half0382_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0382.rows
    GramData.Hexagon.Block022.half0382Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0382Plan = true :=
  (Bool.and_eq_true_iff.mp half0382_checked).2

private theorem half0383_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0383, GramData.Hexagon.Block022.half0383Geometry, half0383, half0383Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0383_check : check GramData.Hexagon.Block022.half0383 GramData.Hexagon.Block022.half0383Geometry half0383 = true :=
  (Bool.and_eq_true_iff.mp half0383_checked).1
theorem half0383_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0383.rows
    GramData.Hexagon.Block022.half0383Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0383Plan = true :=
  (Bool.and_eq_true_iff.mp half0383_checked).2

private theorem half0384_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0384, GramData.Hexagon.Block022.half0384Geometry, half0384, half0384Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0384_check : check GramData.Hexagon.Block022.half0384 GramData.Hexagon.Block022.half0384Geometry half0384 = true :=
  (Bool.and_eq_true_iff.mp half0384_checked).1
theorem half0384_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0384.rows
    GramData.Hexagon.Block022.half0384Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0384Plan = true :=
  (Bool.and_eq_true_iff.mp half0384_checked).2

private theorem half0385_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0385, GramData.Hexagon.Block022.half0385Geometry, half0385, half0385Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0385_check : check GramData.Hexagon.Block022.half0385 GramData.Hexagon.Block022.half0385Geometry half0385 = true :=
  (Bool.and_eq_true_iff.mp half0385_checked).1
theorem half0385_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0385.rows
    GramData.Hexagon.Block022.half0385Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0385Plan = true :=
  (Bool.and_eq_true_iff.mp half0385_checked).2

private theorem half0386_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0386, GramData.Hexagon.Block022.half0386Geometry, half0386, half0386Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0386_check : check GramData.Hexagon.Block022.half0386 GramData.Hexagon.Block022.half0386Geometry half0386 = true :=
  (Bool.and_eq_true_iff.mp half0386_checked).1
theorem half0386_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0386.rows
    GramData.Hexagon.Block022.half0386Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0386Plan = true :=
  (Bool.and_eq_true_iff.mp half0386_checked).2

private theorem half0387_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0387, GramData.Hexagon.Block022.half0387Geometry, half0387, half0387Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0387_check : check GramData.Hexagon.Block022.half0387 GramData.Hexagon.Block022.half0387Geometry half0387 = true :=
  (Bool.and_eq_true_iff.mp half0387_checked).1
theorem half0387_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0387.rows
    GramData.Hexagon.Block022.half0387Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0387Plan = true :=
  (Bool.and_eq_true_iff.mp half0387_checked).2

private theorem half0388_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0388, GramData.Hexagon.Block022.half0388Geometry, half0388, half0388Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0388_check : check GramData.Hexagon.Block022.half0388 GramData.Hexagon.Block022.half0388Geometry half0388 = true :=
  (Bool.and_eq_true_iff.mp half0388_checked).1
theorem half0388_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0388.rows
    GramData.Hexagon.Block022.half0388Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0388Plan = true :=
  (Bool.and_eq_true_iff.mp half0388_checked).2

private theorem half0389_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0389, GramData.Hexagon.Block022.half0389Geometry, half0389, half0389Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0389_check : check GramData.Hexagon.Block022.half0389 GramData.Hexagon.Block022.half0389Geometry half0389 = true :=
  (Bool.and_eq_true_iff.mp half0389_checked).1
theorem half0389_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0389.rows
    GramData.Hexagon.Block022.half0389Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0389Plan = true :=
  (Bool.and_eq_true_iff.mp half0389_checked).2

private theorem half0390_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0390, GramData.Hexagon.Block022.half0390Geometry, half0390, half0390Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0390_check : check GramData.Hexagon.Block022.half0390 GramData.Hexagon.Block022.half0390Geometry half0390 = true :=
  (Bool.and_eq_true_iff.mp half0390_checked).1
theorem half0390_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0390.rows
    GramData.Hexagon.Block022.half0390Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0390Plan = true :=
  (Bool.and_eq_true_iff.mp half0390_checked).2

private theorem half0391_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block022.half0391, GramData.Hexagon.Block022.half0391Geometry, half0391, half0391Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0391_check : check GramData.Hexagon.Block022.half0391 GramData.Hexagon.Block022.half0391Geometry half0391 = true :=
  (Bool.and_eq_true_iff.mp half0391_checked).1
theorem half0391_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block022.half0391.rows
    GramData.Hexagon.Block022.half0391Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0391Plan = true :=
  (Bool.and_eq_true_iff.mp half0391_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block022
