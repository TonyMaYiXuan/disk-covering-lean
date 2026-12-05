module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block012
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block012
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block012
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -fdkc4m 1 6366q0 1 -fvqfcm 1 4m3qwy @4,2 i6381 @4,1 1h2ft3 0 1nnqhj 2l4xlt 1 gc1l78 1 -eypl0t 1 71hxej @i,3 -4m3qwz 1 @q,2 -6366q1 @m,3 @4,1 \
@m,3 -7ytnij 1 ehqak8 @m,r @1u,4 -g8ttoz 1 33k8ci @4,2 v9hke @4,1 2zlydj 0 1mxba2 @1u,8 @i,2 -33k8cj @18,5 @m,2 @4,1 @m,3 -6kg99v 1 f6eo01 @m,r @3k,4 \
@1u,5 d3ece @4,1 1ijikh 0 19y32v 11dth3 1 gi76co @18,9 @36,4 @m,2 @4,1 @m,3 @1u,c @m,i -g2x9fl 1 3uzjlf @1u,6 5wk9f @4,1 rfb8y 0 2bacy4 9cnud 1 gjatqw \
@18,9 @q,2 -3uzjlg @m,3 @4,1 @m,3 @1u,c @m,i @3o,4 @1y,4 @4,1 76u30 @4,1 r47bk 0 2eq0v9 @3o,8 @14,4 @32,4 @m,2 @4,1 @m,3 -79xf8i 1 eunuif @m,r @5i,d \
2ekgjw @1u,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0213 : Certificate := decoded.getD 0 defaultCertificate
def half0213Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0214 : Certificate := decoded.getD 1 defaultCertificate
def half0214Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0215 : Certificate := decoded.getD 2 defaultCertificate
def half0215Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0216 : Certificate := decoded.getD 3 defaultCertificate
def half0216Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0217 : Certificate := decoded.getD 4 defaultCertificate
def half0217Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0218 : Certificate := decoded.getD 5 defaultCertificate
def half0218Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0219 : Certificate := decoded.getD 6 defaultCertificate
def half0219Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0220 : Certificate := decoded.getD 7 defaultCertificate
def half0220Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0221 : Certificate := decoded.getD 8 defaultCertificate
def half0221Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0222 : Certificate := decoded.getD 9 defaultCertificate
def half0222Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0223 : Certificate := decoded.getD 10 defaultCertificate
def half0223Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0224 : Certificate := decoded.getD 11 defaultCertificate
def half0224Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0225 : Certificate := decoded.getD 12 defaultCertificate
def half0225Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0226 : Certificate := decoded.getD 13 defaultCertificate
def half0226Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0227 : Certificate := decoded.getD 14 defaultCertificate
def half0227Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0228 : Certificate := decoded.getD 15 defaultCertificate
def half0228Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block012.half0213, GramData.Block012.half0213Geometry, half0213, half0213Plan⟩,
  ⟨GramData.Block012.half0214, GramData.Block012.half0214Geometry, half0214, half0214Plan⟩,
  ⟨GramData.Block012.half0215, GramData.Block012.half0215Geometry, half0215, half0215Plan⟩,
  ⟨GramData.Block012.half0216, GramData.Block012.half0216Geometry, half0216, half0216Plan⟩,
  ⟨GramData.Block012.half0217, GramData.Block012.half0217Geometry, half0217, half0217Plan⟩,
  ⟨GramData.Block012.half0218, GramData.Block012.half0218Geometry, half0218, half0218Plan⟩,
  ⟨GramData.Block012.half0219, GramData.Block012.half0219Geometry, half0219, half0219Plan⟩,
  ⟨GramData.Block012.half0220, GramData.Block012.half0220Geometry, half0220, half0220Plan⟩,
  ⟨GramData.Block012.half0221, GramData.Block012.half0221Geometry, half0221, half0221Plan⟩,
  ⟨GramData.Block012.half0222, GramData.Block012.half0222Geometry, half0222, half0222Plan⟩,
  ⟨GramData.Block012.half0223, GramData.Block012.half0223Geometry, half0223, half0223Plan⟩,
  ⟨GramData.Block012.half0224, GramData.Block012.half0224Geometry, half0224, half0224Plan⟩,
  ⟨GramData.Block012.half0225, GramData.Block012.half0225Geometry, half0225, half0225Plan⟩,
  ⟨GramData.Block012.half0226, GramData.Block012.half0226Geometry, half0226, half0226Plan⟩,
  ⟨GramData.Block012.half0227, GramData.Block012.half0227Geometry, half0227, half0227Plan⟩,
  ⟨GramData.Block012.half0228, GramData.Block012.half0228Geometry, half0228, half0228Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0213_checked : Entry.check
    ⟨GramData.Block012.half0213, GramData.Block012.half0213Geometry, half0213, half0213Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0213_check : check GramData.Block012.half0213 GramData.Block012.half0213Geometry half0213 = true :=
  (Bool.and_eq_true_iff.mp half0213_checked).1
theorem half0213_plan_check : HalfRowSemantics.check GramData.Block012.half0213.rows
    GramData.Block012.half0213Geometry HalfCapacityData.lines half0213Plan = true :=
  (Bool.and_eq_true_iff.mp half0213_checked).2

private theorem half0214_checked : Entry.check
    ⟨GramData.Block012.half0214, GramData.Block012.half0214Geometry, half0214, half0214Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0214_check : check GramData.Block012.half0214 GramData.Block012.half0214Geometry half0214 = true :=
  (Bool.and_eq_true_iff.mp half0214_checked).1
theorem half0214_plan_check : HalfRowSemantics.check GramData.Block012.half0214.rows
    GramData.Block012.half0214Geometry HalfCapacityData.lines half0214Plan = true :=
  (Bool.and_eq_true_iff.mp half0214_checked).2

private theorem half0215_checked : Entry.check
    ⟨GramData.Block012.half0215, GramData.Block012.half0215Geometry, half0215, half0215Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0215_check : check GramData.Block012.half0215 GramData.Block012.half0215Geometry half0215 = true :=
  (Bool.and_eq_true_iff.mp half0215_checked).1
theorem half0215_plan_check : HalfRowSemantics.check GramData.Block012.half0215.rows
    GramData.Block012.half0215Geometry HalfCapacityData.lines half0215Plan = true :=
  (Bool.and_eq_true_iff.mp half0215_checked).2

private theorem half0216_checked : Entry.check
    ⟨GramData.Block012.half0216, GramData.Block012.half0216Geometry, half0216, half0216Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0216_check : check GramData.Block012.half0216 GramData.Block012.half0216Geometry half0216 = true :=
  (Bool.and_eq_true_iff.mp half0216_checked).1
theorem half0216_plan_check : HalfRowSemantics.check GramData.Block012.half0216.rows
    GramData.Block012.half0216Geometry HalfCapacityData.lines half0216Plan = true :=
  (Bool.and_eq_true_iff.mp half0216_checked).2

private theorem half0217_checked : Entry.check
    ⟨GramData.Block012.half0217, GramData.Block012.half0217Geometry, half0217, half0217Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0217_check : check GramData.Block012.half0217 GramData.Block012.half0217Geometry half0217 = true :=
  (Bool.and_eq_true_iff.mp half0217_checked).1
theorem half0217_plan_check : HalfRowSemantics.check GramData.Block012.half0217.rows
    GramData.Block012.half0217Geometry HalfCapacityData.lines half0217Plan = true :=
  (Bool.and_eq_true_iff.mp half0217_checked).2

private theorem half0218_checked : Entry.check
    ⟨GramData.Block012.half0218, GramData.Block012.half0218Geometry, half0218, half0218Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0218_check : check GramData.Block012.half0218 GramData.Block012.half0218Geometry half0218 = true :=
  (Bool.and_eq_true_iff.mp half0218_checked).1
theorem half0218_plan_check : HalfRowSemantics.check GramData.Block012.half0218.rows
    GramData.Block012.half0218Geometry HalfCapacityData.lines half0218Plan = true :=
  (Bool.and_eq_true_iff.mp half0218_checked).2

private theorem half0219_checked : Entry.check
    ⟨GramData.Block012.half0219, GramData.Block012.half0219Geometry, half0219, half0219Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0219_check : check GramData.Block012.half0219 GramData.Block012.half0219Geometry half0219 = true :=
  (Bool.and_eq_true_iff.mp half0219_checked).1
theorem half0219_plan_check : HalfRowSemantics.check GramData.Block012.half0219.rows
    GramData.Block012.half0219Geometry HalfCapacityData.lines half0219Plan = true :=
  (Bool.and_eq_true_iff.mp half0219_checked).2

private theorem half0220_checked : Entry.check
    ⟨GramData.Block012.half0220, GramData.Block012.half0220Geometry, half0220, half0220Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0220_check : check GramData.Block012.half0220 GramData.Block012.half0220Geometry half0220 = true :=
  (Bool.and_eq_true_iff.mp half0220_checked).1
theorem half0220_plan_check : HalfRowSemantics.check GramData.Block012.half0220.rows
    GramData.Block012.half0220Geometry HalfCapacityData.lines half0220Plan = true :=
  (Bool.and_eq_true_iff.mp half0220_checked).2

private theorem half0221_checked : Entry.check
    ⟨GramData.Block012.half0221, GramData.Block012.half0221Geometry, half0221, half0221Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0221_check : check GramData.Block012.half0221 GramData.Block012.half0221Geometry half0221 = true :=
  (Bool.and_eq_true_iff.mp half0221_checked).1
theorem half0221_plan_check : HalfRowSemantics.check GramData.Block012.half0221.rows
    GramData.Block012.half0221Geometry HalfCapacityData.lines half0221Plan = true :=
  (Bool.and_eq_true_iff.mp half0221_checked).2

private theorem half0222_checked : Entry.check
    ⟨GramData.Block012.half0222, GramData.Block012.half0222Geometry, half0222, half0222Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0222_check : check GramData.Block012.half0222 GramData.Block012.half0222Geometry half0222 = true :=
  (Bool.and_eq_true_iff.mp half0222_checked).1
theorem half0222_plan_check : HalfRowSemantics.check GramData.Block012.half0222.rows
    GramData.Block012.half0222Geometry HalfCapacityData.lines half0222Plan = true :=
  (Bool.and_eq_true_iff.mp half0222_checked).2

private theorem half0223_checked : Entry.check
    ⟨GramData.Block012.half0223, GramData.Block012.half0223Geometry, half0223, half0223Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0223_check : check GramData.Block012.half0223 GramData.Block012.half0223Geometry half0223 = true :=
  (Bool.and_eq_true_iff.mp half0223_checked).1
theorem half0223_plan_check : HalfRowSemantics.check GramData.Block012.half0223.rows
    GramData.Block012.half0223Geometry HalfCapacityData.lines half0223Plan = true :=
  (Bool.and_eq_true_iff.mp half0223_checked).2

private theorem half0224_checked : Entry.check
    ⟨GramData.Block012.half0224, GramData.Block012.half0224Geometry, half0224, half0224Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0224_check : check GramData.Block012.half0224 GramData.Block012.half0224Geometry half0224 = true :=
  (Bool.and_eq_true_iff.mp half0224_checked).1
theorem half0224_plan_check : HalfRowSemantics.check GramData.Block012.half0224.rows
    GramData.Block012.half0224Geometry HalfCapacityData.lines half0224Plan = true :=
  (Bool.and_eq_true_iff.mp half0224_checked).2

private theorem half0225_checked : Entry.check
    ⟨GramData.Block012.half0225, GramData.Block012.half0225Geometry, half0225, half0225Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0225_check : check GramData.Block012.half0225 GramData.Block012.half0225Geometry half0225 = true :=
  (Bool.and_eq_true_iff.mp half0225_checked).1
theorem half0225_plan_check : HalfRowSemantics.check GramData.Block012.half0225.rows
    GramData.Block012.half0225Geometry HalfCapacityData.lines half0225Plan = true :=
  (Bool.and_eq_true_iff.mp half0225_checked).2

private theorem half0226_checked : Entry.check
    ⟨GramData.Block012.half0226, GramData.Block012.half0226Geometry, half0226, half0226Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0226_check : check GramData.Block012.half0226 GramData.Block012.half0226Geometry half0226 = true :=
  (Bool.and_eq_true_iff.mp half0226_checked).1
theorem half0226_plan_check : HalfRowSemantics.check GramData.Block012.half0226.rows
    GramData.Block012.half0226Geometry HalfCapacityData.lines half0226Plan = true :=
  (Bool.and_eq_true_iff.mp half0226_checked).2

private theorem half0227_checked : Entry.check
    ⟨GramData.Block012.half0227, GramData.Block012.half0227Geometry, half0227, half0227Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0227_check : check GramData.Block012.half0227 GramData.Block012.half0227Geometry half0227 = true :=
  (Bool.and_eq_true_iff.mp half0227_checked).1
theorem half0227_plan_check : HalfRowSemantics.check GramData.Block012.half0227.rows
    GramData.Block012.half0227Geometry HalfCapacityData.lines half0227Plan = true :=
  (Bool.and_eq_true_iff.mp half0227_checked).2

private theorem half0228_checked : Entry.check
    ⟨GramData.Block012.half0228, GramData.Block012.half0228Geometry, half0228, half0228Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0228_check : check GramData.Block012.half0228 GramData.Block012.half0228Geometry half0228 = true :=
  (Bool.and_eq_true_iff.mp half0228_checked).1
theorem half0228_plan_check : HalfRowSemantics.check GramData.Block012.half0228.rows
    GramData.Block012.half0228Geometry HalfCapacityData.lines half0228Plan = true :=
  (Bool.and_eq_true_iff.mp half0228_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block012
