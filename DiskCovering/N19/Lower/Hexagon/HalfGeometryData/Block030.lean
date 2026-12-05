module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Block030
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Block030
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.HalfGeometryData.Block030
open HalfGeometryCertificate HalfGeometryData.Codec

private def payload : CompactData.Payload :=
  ⟨353, "g -g2x9fl 1 3uzjlf 1 -g8ttoz 1 33k8ci @4,2 5wk9f @4,1 rfb8y xjq93 27lsxj 9cnud 1 gjatqw 1 -eypl0t 1 71hxej @i,3 -33k8cj 1 @q,2 -3uzjlg @m,3 @4,1 \
@m,3 -6kg99v 1 f6eo01 @m,r -fvqfcm 1 4m3qwy @m,3 @1y,2 @4,1 76u30 @4,1 r47bk 13ot2p 246kix 11dth3 1 gi76co @m,5 @14,4 @q,2 -4m3qwz @m,3 @4,1 @m,3 -79xf8i \
1 eunuif @m,t @3o,a 28fccz 1m8a3i @3o,k @m,2 @3o,k @m,a @3o,c 2bcckr 1lopbp @3o,k @m,2 @3o,k @m,a @1u,4 @3o,5 d3ece @4,1 1ijikh 28e194 1oku8h @1u,8 @32,4 \
@18,4 @m,2 @4,1 @m,3 @3o,c @m,i @1u,c 32waxz 1hc1yp @1u,8"⟩

@[no_expose] def decoded : Array Certificate :=
  HalfGeometryData.Codec.decodeBlock payload

@[no_expose] def half0504 : Certificate := decoded.getD 0 defaultCertificate
def half0504Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0505 : Certificate := decoded.getD 1 defaultCertificate
def half0505Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0506 : Certificate := decoded.getD 2 defaultCertificate
def half0506Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0507 : Certificate := decoded.getD 3 defaultCertificate
def half0507Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0508 : Certificate := decoded.getD 4 defaultCertificate
def half0508Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0509 : Certificate := decoded.getD 5 defaultCertificate
def half0509Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0510 : Certificate := decoded.getD 6 defaultCertificate
def half0510Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0511 : Certificate := decoded.getD 7 defaultCertificate
def half0511Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0512 : Certificate := decoded.getD 8 defaultCertificate
def half0512Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0513 : Certificate := decoded.getD 9 defaultCertificate
def half0513Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0514 : Certificate := decoded.getD 10 defaultCertificate
def half0514Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0515 : Certificate := decoded.getD 11 defaultCertificate
def half0515Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0516 : Certificate := decoded.getD 12 defaultCertificate
def half0516Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0517 : Certificate := decoded.getD 13 defaultCertificate
def half0517Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0518 : Certificate := decoded.getD 14 defaultCertificate
def half0518Plan : HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0519 : Certificate := decoded.getD 15 defaultCertificate
def half0519Plan : HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Block030.half0504, GramData.Block030.half0504Geometry, half0504, half0504Plan⟩,
  ⟨GramData.Block030.half0505, GramData.Block030.half0505Geometry, half0505, half0505Plan⟩,
  ⟨GramData.Block030.half0506, GramData.Block030.half0506Geometry, half0506, half0506Plan⟩,
  ⟨GramData.Block030.half0507, GramData.Block030.half0507Geometry, half0507, half0507Plan⟩,
  ⟨GramData.Block030.half0508, GramData.Block030.half0508Geometry, half0508, half0508Plan⟩,
  ⟨GramData.Block030.half0509, GramData.Block030.half0509Geometry, half0509, half0509Plan⟩,
  ⟨GramData.Block030.half0510, GramData.Block030.half0510Geometry, half0510, half0510Plan⟩,
  ⟨GramData.Block030.half0511, GramData.Block030.half0511Geometry, half0511, half0511Plan⟩,
  ⟨GramData.Block030.half0512, GramData.Block030.half0512Geometry, half0512, half0512Plan⟩,
  ⟨GramData.Block030.half0513, GramData.Block030.half0513Geometry, half0513, half0513Plan⟩,
  ⟨GramData.Block030.half0514, GramData.Block030.half0514Geometry, half0514, half0514Plan⟩,
  ⟨GramData.Block030.half0515, GramData.Block030.half0515Geometry, half0515, half0515Plan⟩,
  ⟨GramData.Block030.half0516, GramData.Block030.half0516Geometry, half0516, half0516Plan⟩,
  ⟨GramData.Block030.half0517, GramData.Block030.half0517Geometry, half0517, half0517Plan⟩,
  ⟨GramData.Block030.half0518, GramData.Block030.half0518Geometry, half0518, half0518Plan⟩,
  ⟨GramData.Block030.half0519, GramData.Block030.half0519Geometry, half0519, half0519Plan⟩]

theorem checked : rows.all Entry.check = true := by
  native_decide

private theorem half0504_checked : Entry.check
    ⟨GramData.Block030.half0504, GramData.Block030.half0504Geometry, half0504, half0504Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0504_check : check GramData.Block030.half0504 GramData.Block030.half0504Geometry half0504 = true :=
  (Bool.and_eq_true_iff.mp half0504_checked).1
theorem half0504_plan_check : HalfRowSemantics.check GramData.Block030.half0504.rows
    GramData.Block030.half0504Geometry HalfCapacityData.lines half0504Plan = true :=
  (Bool.and_eq_true_iff.mp half0504_checked).2

private theorem half0505_checked : Entry.check
    ⟨GramData.Block030.half0505, GramData.Block030.half0505Geometry, half0505, half0505Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0505_check : check GramData.Block030.half0505 GramData.Block030.half0505Geometry half0505 = true :=
  (Bool.and_eq_true_iff.mp half0505_checked).1
theorem half0505_plan_check : HalfRowSemantics.check GramData.Block030.half0505.rows
    GramData.Block030.half0505Geometry HalfCapacityData.lines half0505Plan = true :=
  (Bool.and_eq_true_iff.mp half0505_checked).2

private theorem half0506_checked : Entry.check
    ⟨GramData.Block030.half0506, GramData.Block030.half0506Geometry, half0506, half0506Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0506_check : check GramData.Block030.half0506 GramData.Block030.half0506Geometry half0506 = true :=
  (Bool.and_eq_true_iff.mp half0506_checked).1
theorem half0506_plan_check : HalfRowSemantics.check GramData.Block030.half0506.rows
    GramData.Block030.half0506Geometry HalfCapacityData.lines half0506Plan = true :=
  (Bool.and_eq_true_iff.mp half0506_checked).2

private theorem half0507_checked : Entry.check
    ⟨GramData.Block030.half0507, GramData.Block030.half0507Geometry, half0507, half0507Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0507_check : check GramData.Block030.half0507 GramData.Block030.half0507Geometry half0507 = true :=
  (Bool.and_eq_true_iff.mp half0507_checked).1
theorem half0507_plan_check : HalfRowSemantics.check GramData.Block030.half0507.rows
    GramData.Block030.half0507Geometry HalfCapacityData.lines half0507Plan = true :=
  (Bool.and_eq_true_iff.mp half0507_checked).2

private theorem half0508_checked : Entry.check
    ⟨GramData.Block030.half0508, GramData.Block030.half0508Geometry, half0508, half0508Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0508_check : check GramData.Block030.half0508 GramData.Block030.half0508Geometry half0508 = true :=
  (Bool.and_eq_true_iff.mp half0508_checked).1
theorem half0508_plan_check : HalfRowSemantics.check GramData.Block030.half0508.rows
    GramData.Block030.half0508Geometry HalfCapacityData.lines half0508Plan = true :=
  (Bool.and_eq_true_iff.mp half0508_checked).2

private theorem half0509_checked : Entry.check
    ⟨GramData.Block030.half0509, GramData.Block030.half0509Geometry, half0509, half0509Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0509_check : check GramData.Block030.half0509 GramData.Block030.half0509Geometry half0509 = true :=
  (Bool.and_eq_true_iff.mp half0509_checked).1
theorem half0509_plan_check : HalfRowSemantics.check GramData.Block030.half0509.rows
    GramData.Block030.half0509Geometry HalfCapacityData.lines half0509Plan = true :=
  (Bool.and_eq_true_iff.mp half0509_checked).2

private theorem half0510_checked : Entry.check
    ⟨GramData.Block030.half0510, GramData.Block030.half0510Geometry, half0510, half0510Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0510_check : check GramData.Block030.half0510 GramData.Block030.half0510Geometry half0510 = true :=
  (Bool.and_eq_true_iff.mp half0510_checked).1
theorem half0510_plan_check : HalfRowSemantics.check GramData.Block030.half0510.rows
    GramData.Block030.half0510Geometry HalfCapacityData.lines half0510Plan = true :=
  (Bool.and_eq_true_iff.mp half0510_checked).2

private theorem half0511_checked : Entry.check
    ⟨GramData.Block030.half0511, GramData.Block030.half0511Geometry, half0511, half0511Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0511_check : check GramData.Block030.half0511 GramData.Block030.half0511Geometry half0511 = true :=
  (Bool.and_eq_true_iff.mp half0511_checked).1
theorem half0511_plan_check : HalfRowSemantics.check GramData.Block030.half0511.rows
    GramData.Block030.half0511Geometry HalfCapacityData.lines half0511Plan = true :=
  (Bool.and_eq_true_iff.mp half0511_checked).2

private theorem half0512_checked : Entry.check
    ⟨GramData.Block030.half0512, GramData.Block030.half0512Geometry, half0512, half0512Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0512_check : check GramData.Block030.half0512 GramData.Block030.half0512Geometry half0512 = true :=
  (Bool.and_eq_true_iff.mp half0512_checked).1
theorem half0512_plan_check : HalfRowSemantics.check GramData.Block030.half0512.rows
    GramData.Block030.half0512Geometry HalfCapacityData.lines half0512Plan = true :=
  (Bool.and_eq_true_iff.mp half0512_checked).2

private theorem half0513_checked : Entry.check
    ⟨GramData.Block030.half0513, GramData.Block030.half0513Geometry, half0513, half0513Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0513_check : check GramData.Block030.half0513 GramData.Block030.half0513Geometry half0513 = true :=
  (Bool.and_eq_true_iff.mp half0513_checked).1
theorem half0513_plan_check : HalfRowSemantics.check GramData.Block030.half0513.rows
    GramData.Block030.half0513Geometry HalfCapacityData.lines half0513Plan = true :=
  (Bool.and_eq_true_iff.mp half0513_checked).2

private theorem half0514_checked : Entry.check
    ⟨GramData.Block030.half0514, GramData.Block030.half0514Geometry, half0514, half0514Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0514_check : check GramData.Block030.half0514 GramData.Block030.half0514Geometry half0514 = true :=
  (Bool.and_eq_true_iff.mp half0514_checked).1
theorem half0514_plan_check : HalfRowSemantics.check GramData.Block030.half0514.rows
    GramData.Block030.half0514Geometry HalfCapacityData.lines half0514Plan = true :=
  (Bool.and_eq_true_iff.mp half0514_checked).2

private theorem half0515_checked : Entry.check
    ⟨GramData.Block030.half0515, GramData.Block030.half0515Geometry, half0515, half0515Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0515_check : check GramData.Block030.half0515 GramData.Block030.half0515Geometry half0515 = true :=
  (Bool.and_eq_true_iff.mp half0515_checked).1
theorem half0515_plan_check : HalfRowSemantics.check GramData.Block030.half0515.rows
    GramData.Block030.half0515Geometry HalfCapacityData.lines half0515Plan = true :=
  (Bool.and_eq_true_iff.mp half0515_checked).2

private theorem half0516_checked : Entry.check
    ⟨GramData.Block030.half0516, GramData.Block030.half0516Geometry, half0516, half0516Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0516_check : check GramData.Block030.half0516 GramData.Block030.half0516Geometry half0516 = true :=
  (Bool.and_eq_true_iff.mp half0516_checked).1
theorem half0516_plan_check : HalfRowSemantics.check GramData.Block030.half0516.rows
    GramData.Block030.half0516Geometry HalfCapacityData.lines half0516Plan = true :=
  (Bool.and_eq_true_iff.mp half0516_checked).2

private theorem half0517_checked : Entry.check
    ⟨GramData.Block030.half0517, GramData.Block030.half0517Geometry, half0517, half0517Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0517_check : check GramData.Block030.half0517 GramData.Block030.half0517Geometry half0517 = true :=
  (Bool.and_eq_true_iff.mp half0517_checked).1
theorem half0517_plan_check : HalfRowSemantics.check GramData.Block030.half0517.rows
    GramData.Block030.half0517Geometry HalfCapacityData.lines half0517Plan = true :=
  (Bool.and_eq_true_iff.mp half0517_checked).2

private theorem half0518_checked : Entry.check
    ⟨GramData.Block030.half0518, GramData.Block030.half0518Geometry, half0518, half0518Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0518_check : check GramData.Block030.half0518 GramData.Block030.half0518Geometry half0518 = true :=
  (Bool.and_eq_true_iff.mp half0518_checked).1
theorem half0518_plan_check : HalfRowSemantics.check GramData.Block030.half0518.rows
    GramData.Block030.half0518Geometry HalfCapacityData.lines half0518Plan = true :=
  (Bool.and_eq_true_iff.mp half0518_checked).2

private theorem half0519_checked : Entry.check
    ⟨GramData.Block030.half0519, GramData.Block030.half0519Geometry, half0519, half0519Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0519_check : check GramData.Block030.half0519 GramData.Block030.half0519Geometry half0519 = true :=
  (Bool.and_eq_true_iff.mp half0519_checked).1
theorem half0519_plan_check : HalfRowSemantics.check GramData.Block030.half0519.rows
    GramData.Block030.half0519Geometry HalfCapacityData.lines half0519Plan = true :=
  (Bool.and_eq_true_iff.mp half0519_checked).2

end DiskCovering.N19.Hexagon.HalfGeometryData.Block030
