module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block013
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block013
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block013
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UK_4Ry7^ULI5-1m:)0(x]QO8m75[S&a+vS5Gl)(0]-pT?9##:SSN:Rn8&WW%5haq8D6jZwzJa#@efSua4n8nzynOMA^;Q-L@mfB!UH5ImR4+ptqzC?tY?%g50*Tcz8iNw%HDyKPXe:I0t&zdvj8e2mhEV4z9dlt-nM@C,i.zrfQ&ie=#1-v03mDRvV$p83g/thG5[~bNTMbHq5[FSQxFvc%a,3sq1y+*5s(E_NT@QBfP%S$0t(fs2-eFv4VN]7z(HOi0R;K*3~&@@vVbIn:Jk3t,nak]BPtw:W7%1.dkom1mwhQ8xilyN1VaH+R3P-T0,$sN0W/fB)3!!h3.XY#"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0229 : Certificate := decoded.getD 0 defaultCertificate
def half0229Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0230 : Certificate := decoded.getD 1 defaultCertificate
def half0230Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0231 : Certificate := decoded.getD 2 defaultCertificate
def half0231Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0232 : Certificate := decoded.getD 3 defaultCertificate
def half0232Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0233 : Certificate := decoded.getD 4 defaultCertificate
def half0233Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0234 : Certificate := decoded.getD 5 defaultCertificate
def half0234Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0235 : Certificate := decoded.getD 6 defaultCertificate
def half0235Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0236 : Certificate := decoded.getD 7 defaultCertificate
def half0236Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0237 : Certificate := decoded.getD 8 defaultCertificate
def half0237Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0238 : Certificate := decoded.getD 9 defaultCertificate
def half0238Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0239 : Certificate := decoded.getD 10 defaultCertificate
def half0239Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0240 : Certificate := decoded.getD 11 defaultCertificate
def half0240Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0241 : Certificate := decoded.getD 12 defaultCertificate
def half0241Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0242 : Certificate := decoded.getD 13 defaultCertificate
def half0242Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0243 : Certificate := decoded.getD 14 defaultCertificate
def half0243Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0244 : Certificate := decoded.getD 15 defaultCertificate
def half0244Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block013.half0229, GramData.Hexagon.Block013.half0229Geometry, half0229, half0229Plan⟩,
  ⟨GramData.Hexagon.Block013.half0230, GramData.Hexagon.Block013.half0230Geometry, half0230, half0230Plan⟩,
  ⟨GramData.Hexagon.Block013.half0231, GramData.Hexagon.Block013.half0231Geometry, half0231, half0231Plan⟩,
  ⟨GramData.Hexagon.Block013.half0232, GramData.Hexagon.Block013.half0232Geometry, half0232, half0232Plan⟩,
  ⟨GramData.Hexagon.Block013.half0233, GramData.Hexagon.Block013.half0233Geometry, half0233, half0233Plan⟩,
  ⟨GramData.Hexagon.Block013.half0234, GramData.Hexagon.Block013.half0234Geometry, half0234, half0234Plan⟩,
  ⟨GramData.Hexagon.Block013.half0235, GramData.Hexagon.Block013.half0235Geometry, half0235, half0235Plan⟩,
  ⟨GramData.Hexagon.Block013.half0236, GramData.Hexagon.Block013.half0236Geometry, half0236, half0236Plan⟩,
  ⟨GramData.Hexagon.Block013.half0237, GramData.Hexagon.Block013.half0237Geometry, half0237, half0237Plan⟩,
  ⟨GramData.Hexagon.Block013.half0238, GramData.Hexagon.Block013.half0238Geometry, half0238, half0238Plan⟩,
  ⟨GramData.Hexagon.Block013.half0239, GramData.Hexagon.Block013.half0239Geometry, half0239, half0239Plan⟩,
  ⟨GramData.Hexagon.Block013.half0240, GramData.Hexagon.Block013.half0240Geometry, half0240, half0240Plan⟩,
  ⟨GramData.Hexagon.Block013.half0241, GramData.Hexagon.Block013.half0241Geometry, half0241, half0241Plan⟩,
  ⟨GramData.Hexagon.Block013.half0242, GramData.Hexagon.Block013.half0242Geometry, half0242, half0242Plan⟩,
  ⟨GramData.Hexagon.Block013.half0243, GramData.Hexagon.Block013.half0243Geometry, half0243, half0243Plan⟩,
  ⟨GramData.Hexagon.Block013.half0244, GramData.Hexagon.Block013.half0244Geometry, half0244, half0244Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0229_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0229, GramData.Hexagon.Block013.half0229Geometry, half0229, half0229Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0229_check : check GramData.Hexagon.Block013.half0229 GramData.Hexagon.Block013.half0229Geometry half0229 = true :=
  (Bool.and_eq_true_iff.mp half0229_checked).1
theorem half0229_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0229.rows
    GramData.Hexagon.Block013.half0229Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0229Plan = true :=
  (Bool.and_eq_true_iff.mp half0229_checked).2

private theorem half0230_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0230, GramData.Hexagon.Block013.half0230Geometry, half0230, half0230Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0230_check : check GramData.Hexagon.Block013.half0230 GramData.Hexagon.Block013.half0230Geometry half0230 = true :=
  (Bool.and_eq_true_iff.mp half0230_checked).1
theorem half0230_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0230.rows
    GramData.Hexagon.Block013.half0230Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0230Plan = true :=
  (Bool.and_eq_true_iff.mp half0230_checked).2

private theorem half0231_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0231, GramData.Hexagon.Block013.half0231Geometry, half0231, half0231Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0231_check : check GramData.Hexagon.Block013.half0231 GramData.Hexagon.Block013.half0231Geometry half0231 = true :=
  (Bool.and_eq_true_iff.mp half0231_checked).1
theorem half0231_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0231.rows
    GramData.Hexagon.Block013.half0231Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0231Plan = true :=
  (Bool.and_eq_true_iff.mp half0231_checked).2

private theorem half0232_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0232, GramData.Hexagon.Block013.half0232Geometry, half0232, half0232Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0232_check : check GramData.Hexagon.Block013.half0232 GramData.Hexagon.Block013.half0232Geometry half0232 = true :=
  (Bool.and_eq_true_iff.mp half0232_checked).1
theorem half0232_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0232.rows
    GramData.Hexagon.Block013.half0232Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0232Plan = true :=
  (Bool.and_eq_true_iff.mp half0232_checked).2

private theorem half0233_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0233, GramData.Hexagon.Block013.half0233Geometry, half0233, half0233Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0233_check : check GramData.Hexagon.Block013.half0233 GramData.Hexagon.Block013.half0233Geometry half0233 = true :=
  (Bool.and_eq_true_iff.mp half0233_checked).1
theorem half0233_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0233.rows
    GramData.Hexagon.Block013.half0233Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0233Plan = true :=
  (Bool.and_eq_true_iff.mp half0233_checked).2

private theorem half0234_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0234, GramData.Hexagon.Block013.half0234Geometry, half0234, half0234Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0234_check : check GramData.Hexagon.Block013.half0234 GramData.Hexagon.Block013.half0234Geometry half0234 = true :=
  (Bool.and_eq_true_iff.mp half0234_checked).1
theorem half0234_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0234.rows
    GramData.Hexagon.Block013.half0234Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0234Plan = true :=
  (Bool.and_eq_true_iff.mp half0234_checked).2

private theorem half0235_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0235, GramData.Hexagon.Block013.half0235Geometry, half0235, half0235Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0235_check : check GramData.Hexagon.Block013.half0235 GramData.Hexagon.Block013.half0235Geometry half0235 = true :=
  (Bool.and_eq_true_iff.mp half0235_checked).1
theorem half0235_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0235.rows
    GramData.Hexagon.Block013.half0235Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0235Plan = true :=
  (Bool.and_eq_true_iff.mp half0235_checked).2

private theorem half0236_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0236, GramData.Hexagon.Block013.half0236Geometry, half0236, half0236Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0236_check : check GramData.Hexagon.Block013.half0236 GramData.Hexagon.Block013.half0236Geometry half0236 = true :=
  (Bool.and_eq_true_iff.mp half0236_checked).1
theorem half0236_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0236.rows
    GramData.Hexagon.Block013.half0236Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0236Plan = true :=
  (Bool.and_eq_true_iff.mp half0236_checked).2

private theorem half0237_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0237, GramData.Hexagon.Block013.half0237Geometry, half0237, half0237Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0237_check : check GramData.Hexagon.Block013.half0237 GramData.Hexagon.Block013.half0237Geometry half0237 = true :=
  (Bool.and_eq_true_iff.mp half0237_checked).1
theorem half0237_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0237.rows
    GramData.Hexagon.Block013.half0237Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0237Plan = true :=
  (Bool.and_eq_true_iff.mp half0237_checked).2

private theorem half0238_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0238, GramData.Hexagon.Block013.half0238Geometry, half0238, half0238Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0238_check : check GramData.Hexagon.Block013.half0238 GramData.Hexagon.Block013.half0238Geometry half0238 = true :=
  (Bool.and_eq_true_iff.mp half0238_checked).1
theorem half0238_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0238.rows
    GramData.Hexagon.Block013.half0238Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0238Plan = true :=
  (Bool.and_eq_true_iff.mp half0238_checked).2

private theorem half0239_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0239, GramData.Hexagon.Block013.half0239Geometry, half0239, half0239Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0239_check : check GramData.Hexagon.Block013.half0239 GramData.Hexagon.Block013.half0239Geometry half0239 = true :=
  (Bool.and_eq_true_iff.mp half0239_checked).1
theorem half0239_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0239.rows
    GramData.Hexagon.Block013.half0239Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0239Plan = true :=
  (Bool.and_eq_true_iff.mp half0239_checked).2

private theorem half0240_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0240, GramData.Hexagon.Block013.half0240Geometry, half0240, half0240Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0240_check : check GramData.Hexagon.Block013.half0240 GramData.Hexagon.Block013.half0240Geometry half0240 = true :=
  (Bool.and_eq_true_iff.mp half0240_checked).1
theorem half0240_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0240.rows
    GramData.Hexagon.Block013.half0240Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0240Plan = true :=
  (Bool.and_eq_true_iff.mp half0240_checked).2

private theorem half0241_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0241, GramData.Hexagon.Block013.half0241Geometry, half0241, half0241Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0241_check : check GramData.Hexagon.Block013.half0241 GramData.Hexagon.Block013.half0241Geometry half0241 = true :=
  (Bool.and_eq_true_iff.mp half0241_checked).1
theorem half0241_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0241.rows
    GramData.Hexagon.Block013.half0241Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0241Plan = true :=
  (Bool.and_eq_true_iff.mp half0241_checked).2

private theorem half0242_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0242, GramData.Hexagon.Block013.half0242Geometry, half0242, half0242Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0242_check : check GramData.Hexagon.Block013.half0242 GramData.Hexagon.Block013.half0242Geometry half0242 = true :=
  (Bool.and_eq_true_iff.mp half0242_checked).1
theorem half0242_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0242.rows
    GramData.Hexagon.Block013.half0242Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0242Plan = true :=
  (Bool.and_eq_true_iff.mp half0242_checked).2

private theorem half0243_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0243, GramData.Hexagon.Block013.half0243Geometry, half0243, half0243Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0243_check : check GramData.Hexagon.Block013.half0243 GramData.Hexagon.Block013.half0243Geometry half0243 = true :=
  (Bool.and_eq_true_iff.mp half0243_checked).1
theorem half0243_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0243.rows
    GramData.Hexagon.Block013.half0243Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0243Plan = true :=
  (Bool.and_eq_true_iff.mp half0243_checked).2

private theorem half0244_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block013.half0244, GramData.Hexagon.Block013.half0244Geometry, half0244, half0244Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0244_check : check GramData.Hexagon.Block013.half0244 GramData.Hexagon.Block013.half0244Geometry half0244 = true :=
  (Bool.and_eq_true_iff.mp half0244_checked).1
theorem half0244_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block013.half0244.rows
    GramData.Hexagon.Block013.half0244Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0244Plan = true :=
  (Bool.and_eq_true_iff.mp half0244_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block013
