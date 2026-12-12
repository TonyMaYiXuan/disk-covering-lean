module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block003
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block003
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block003
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UK_4Ml~NELI5-0m:)m_xjgGNp%DTcAmpY]$W1Pz02yUwPncdP+QDdV&Q?VOZtaTc&=y+!nRfYGweFCtVBlLE7YGQM^JhlxflfdI1xQecKvWIH)&F=+dSD^fKowrr%V,cr$(qJ^3gG!-04gK[Q6LajLuHr&h#a;TB9,wX?hz6-+8gv~pHu]4rSiUUrAz:YZ+6NIPADs#m-lHCmGL5os2hk1[bwC9J@cO2D!mTaSRjmm%o-?QS4-#IqF?Ac&:)Ti$(a#W[iP-HR7eCBKp;CDfsg]C)/&hH]X#$7&E)@AA~K/K#(kBW?^42M47/$@oynm.0-Y"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0057 : Certificate := decoded.getD 0 defaultCertificate
def half0057Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0058 : Certificate := decoded.getD 1 defaultCertificate
def half0058Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0059 : Certificate := decoded.getD 2 defaultCertificate
def half0059Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0060 : Certificate := decoded.getD 3 defaultCertificate
def half0060Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0061 : Certificate := decoded.getD 4 defaultCertificate
def half0061Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0062 : Certificate := decoded.getD 5 defaultCertificate
def half0062Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0063 : Certificate := decoded.getD 6 defaultCertificate
def half0063Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0064 : Certificate := decoded.getD 7 defaultCertificate
def half0064Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0065 : Certificate := decoded.getD 8 defaultCertificate
def half0065Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0066 : Certificate := decoded.getD 9 defaultCertificate
def half0066Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0067 : Certificate := decoded.getD 10 defaultCertificate
def half0067Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0068 : Certificate := decoded.getD 11 defaultCertificate
def half0068Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0069 : Certificate := decoded.getD 12 defaultCertificate
def half0069Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0070 : Certificate := decoded.getD 13 defaultCertificate
def half0070Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0071 : Certificate := decoded.getD 14 defaultCertificate
def half0071Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0072 : Certificate := decoded.getD 15 defaultCertificate
def half0072Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block003.half0057, GramData.Hexagon.Block003.half0057Geometry, half0057, half0057Plan⟩,
  ⟨GramData.Hexagon.Block003.half0058, GramData.Hexagon.Block003.half0058Geometry, half0058, half0058Plan⟩,
  ⟨GramData.Hexagon.Block003.half0059, GramData.Hexagon.Block003.half0059Geometry, half0059, half0059Plan⟩,
  ⟨GramData.Hexagon.Block003.half0060, GramData.Hexagon.Block003.half0060Geometry, half0060, half0060Plan⟩,
  ⟨GramData.Hexagon.Block003.half0061, GramData.Hexagon.Block003.half0061Geometry, half0061, half0061Plan⟩,
  ⟨GramData.Hexagon.Block003.half0062, GramData.Hexagon.Block003.half0062Geometry, half0062, half0062Plan⟩,
  ⟨GramData.Hexagon.Block003.half0063, GramData.Hexagon.Block003.half0063Geometry, half0063, half0063Plan⟩,
  ⟨GramData.Hexagon.Block003.half0064, GramData.Hexagon.Block003.half0064Geometry, half0064, half0064Plan⟩,
  ⟨GramData.Hexagon.Block003.half0065, GramData.Hexagon.Block003.half0065Geometry, half0065, half0065Plan⟩,
  ⟨GramData.Hexagon.Block003.half0066, GramData.Hexagon.Block003.half0066Geometry, half0066, half0066Plan⟩,
  ⟨GramData.Hexagon.Block003.half0067, GramData.Hexagon.Block003.half0067Geometry, half0067, half0067Plan⟩,
  ⟨GramData.Hexagon.Block003.half0068, GramData.Hexagon.Block003.half0068Geometry, half0068, half0068Plan⟩,
  ⟨GramData.Hexagon.Block003.half0069, GramData.Hexagon.Block003.half0069Geometry, half0069, half0069Plan⟩,
  ⟨GramData.Hexagon.Block003.half0070, GramData.Hexagon.Block003.half0070Geometry, half0070, half0070Plan⟩,
  ⟨GramData.Hexagon.Block003.half0071, GramData.Hexagon.Block003.half0071Geometry, half0071, half0071Plan⟩,
  ⟨GramData.Hexagon.Block003.half0072, GramData.Hexagon.Block003.half0072Geometry, half0072, half0072Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0057_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0057, GramData.Hexagon.Block003.half0057Geometry, half0057, half0057Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0057_check : check GramData.Hexagon.Block003.half0057 GramData.Hexagon.Block003.half0057Geometry half0057 = true :=
  (Bool.and_eq_true_iff.mp half0057_checked).1
theorem half0057_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0057.rows
    GramData.Hexagon.Block003.half0057Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0057Plan = true :=
  (Bool.and_eq_true_iff.mp half0057_checked).2

private theorem half0058_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0058, GramData.Hexagon.Block003.half0058Geometry, half0058, half0058Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0058_check : check GramData.Hexagon.Block003.half0058 GramData.Hexagon.Block003.half0058Geometry half0058 = true :=
  (Bool.and_eq_true_iff.mp half0058_checked).1
theorem half0058_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0058.rows
    GramData.Hexagon.Block003.half0058Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0058Plan = true :=
  (Bool.and_eq_true_iff.mp half0058_checked).2

private theorem half0059_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0059, GramData.Hexagon.Block003.half0059Geometry, half0059, half0059Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0059_check : check GramData.Hexagon.Block003.half0059 GramData.Hexagon.Block003.half0059Geometry half0059 = true :=
  (Bool.and_eq_true_iff.mp half0059_checked).1
theorem half0059_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0059.rows
    GramData.Hexagon.Block003.half0059Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0059Plan = true :=
  (Bool.and_eq_true_iff.mp half0059_checked).2

private theorem half0060_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0060, GramData.Hexagon.Block003.half0060Geometry, half0060, half0060Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0060_check : check GramData.Hexagon.Block003.half0060 GramData.Hexagon.Block003.half0060Geometry half0060 = true :=
  (Bool.and_eq_true_iff.mp half0060_checked).1
theorem half0060_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0060.rows
    GramData.Hexagon.Block003.half0060Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0060Plan = true :=
  (Bool.and_eq_true_iff.mp half0060_checked).2

private theorem half0061_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0061, GramData.Hexagon.Block003.half0061Geometry, half0061, half0061Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0061_check : check GramData.Hexagon.Block003.half0061 GramData.Hexagon.Block003.half0061Geometry half0061 = true :=
  (Bool.and_eq_true_iff.mp half0061_checked).1
theorem half0061_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0061.rows
    GramData.Hexagon.Block003.half0061Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0061Plan = true :=
  (Bool.and_eq_true_iff.mp half0061_checked).2

private theorem half0062_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0062, GramData.Hexagon.Block003.half0062Geometry, half0062, half0062Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0062_check : check GramData.Hexagon.Block003.half0062 GramData.Hexagon.Block003.half0062Geometry half0062 = true :=
  (Bool.and_eq_true_iff.mp half0062_checked).1
theorem half0062_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0062.rows
    GramData.Hexagon.Block003.half0062Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0062Plan = true :=
  (Bool.and_eq_true_iff.mp half0062_checked).2

private theorem half0063_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0063, GramData.Hexagon.Block003.half0063Geometry, half0063, half0063Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0063_check : check GramData.Hexagon.Block003.half0063 GramData.Hexagon.Block003.half0063Geometry half0063 = true :=
  (Bool.and_eq_true_iff.mp half0063_checked).1
theorem half0063_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0063.rows
    GramData.Hexagon.Block003.half0063Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0063Plan = true :=
  (Bool.and_eq_true_iff.mp half0063_checked).2

private theorem half0064_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0064, GramData.Hexagon.Block003.half0064Geometry, half0064, half0064Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0064_check : check GramData.Hexagon.Block003.half0064 GramData.Hexagon.Block003.half0064Geometry half0064 = true :=
  (Bool.and_eq_true_iff.mp half0064_checked).1
theorem half0064_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0064.rows
    GramData.Hexagon.Block003.half0064Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0064Plan = true :=
  (Bool.and_eq_true_iff.mp half0064_checked).2

private theorem half0065_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0065, GramData.Hexagon.Block003.half0065Geometry, half0065, half0065Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0065_check : check GramData.Hexagon.Block003.half0065 GramData.Hexagon.Block003.half0065Geometry half0065 = true :=
  (Bool.and_eq_true_iff.mp half0065_checked).1
theorem half0065_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0065.rows
    GramData.Hexagon.Block003.half0065Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0065Plan = true :=
  (Bool.and_eq_true_iff.mp half0065_checked).2

private theorem half0066_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0066, GramData.Hexagon.Block003.half0066Geometry, half0066, half0066Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0066_check : check GramData.Hexagon.Block003.half0066 GramData.Hexagon.Block003.half0066Geometry half0066 = true :=
  (Bool.and_eq_true_iff.mp half0066_checked).1
theorem half0066_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0066.rows
    GramData.Hexagon.Block003.half0066Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0066Plan = true :=
  (Bool.and_eq_true_iff.mp half0066_checked).2

private theorem half0067_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0067, GramData.Hexagon.Block003.half0067Geometry, half0067, half0067Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0067_check : check GramData.Hexagon.Block003.half0067 GramData.Hexagon.Block003.half0067Geometry half0067 = true :=
  (Bool.and_eq_true_iff.mp half0067_checked).1
theorem half0067_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0067.rows
    GramData.Hexagon.Block003.half0067Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0067Plan = true :=
  (Bool.and_eq_true_iff.mp half0067_checked).2

private theorem half0068_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0068, GramData.Hexagon.Block003.half0068Geometry, half0068, half0068Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0068_check : check GramData.Hexagon.Block003.half0068 GramData.Hexagon.Block003.half0068Geometry half0068 = true :=
  (Bool.and_eq_true_iff.mp half0068_checked).1
theorem half0068_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0068.rows
    GramData.Hexagon.Block003.half0068Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0068Plan = true :=
  (Bool.and_eq_true_iff.mp half0068_checked).2

private theorem half0069_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0069, GramData.Hexagon.Block003.half0069Geometry, half0069, half0069Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0069_check : check GramData.Hexagon.Block003.half0069 GramData.Hexagon.Block003.half0069Geometry half0069 = true :=
  (Bool.and_eq_true_iff.mp half0069_checked).1
theorem half0069_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0069.rows
    GramData.Hexagon.Block003.half0069Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0069Plan = true :=
  (Bool.and_eq_true_iff.mp half0069_checked).2

private theorem half0070_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0070, GramData.Hexagon.Block003.half0070Geometry, half0070, half0070Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0070_check : check GramData.Hexagon.Block003.half0070 GramData.Hexagon.Block003.half0070Geometry half0070 = true :=
  (Bool.and_eq_true_iff.mp half0070_checked).1
theorem half0070_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0070.rows
    GramData.Hexagon.Block003.half0070Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0070Plan = true :=
  (Bool.and_eq_true_iff.mp half0070_checked).2

private theorem half0071_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0071, GramData.Hexagon.Block003.half0071Geometry, half0071, half0071Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0071_check : check GramData.Hexagon.Block003.half0071 GramData.Hexagon.Block003.half0071Geometry half0071 = true :=
  (Bool.and_eq_true_iff.mp half0071_checked).1
theorem half0071_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0071.rows
    GramData.Hexagon.Block003.half0071Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0071Plan = true :=
  (Bool.and_eq_true_iff.mp half0071_checked).2

private theorem half0072_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block003.half0072, GramData.Hexagon.Block003.half0072Geometry, half0072, half0072Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0072_check : check GramData.Hexagon.Block003.half0072 GramData.Hexagon.Block003.half0072Geometry half0072 = true :=
  (Bool.and_eq_true_iff.mp half0072_checked).1
theorem half0072_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block003.half0072.rows
    GramData.Hexagon.Block003.half0072Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0072Plan = true :=
  (Bool.and_eq_true_iff.mp half0072_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block003
