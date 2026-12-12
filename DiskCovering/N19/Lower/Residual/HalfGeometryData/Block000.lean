module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Block000
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Block000
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Codec
meta import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Exact interval-geometry witnesses and row-semantics plans for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block000
open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨353, r"0RdA(0ssQx9UK_4Rx_;TLI5-G/pQf!t8*:0X08yl(Aj!aq8BaN0A+kg-8x6FnWctr39Bu[9e1HrX;b02vrXZP@efTBa4oJ]!~]&RuZa]!?neBblxD6FR1Am-EsS@T=69M+6+S74gOcVzLL9n[9V-s~^8rSD00-F54n_W0S+XG2*q^EODIWU@C.d2(0aLj&83+VJX2;;jNB_uyhzfy~&.UWKR,LlaWC2t31W.we0J))(IKwQ38rCmjJQLyqQl.bxx4UH-ClnRVP/Uk%3W1OTzwa%GOa,NS0-k%~Y/jutJ5$ct:Xg8P6%zssaURZasg_#NfPz[SA:0a]Z^ZHTki]Cd8=zgx-5DV*z?v;vGtdE%0n0b@R1B&:dIS(aL5Kh.GC+zD%8pw+oz*llWlL7aV1pXo"⟩

@[no_expose] def decoded : Array Certificate :=
  DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0003 : Certificate := decoded.getD 0 defaultCertificate
def half0003Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0004 : Certificate := decoded.getD 1 defaultCertificate
def half0004Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0005 : Certificate := decoded.getD 2 defaultCertificate
def half0005Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0009 : Certificate := decoded.getD 3 defaultCertificate
def half0009Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0010 : Certificate := decoded.getD 4 defaultCertificate
def half0010Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0011 : Certificate := decoded.getD 5 defaultCertificate
def half0011Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0012 : Certificate := decoded.getD 6 defaultCertificate
def half0012Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0013 : Certificate := decoded.getD 7 defaultCertificate
def half0013Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0014 : Certificate := decoded.getD 8 defaultCertificate
def half0014Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0015 : Certificate := decoded.getD 9 defaultCertificate
def half0015Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0016 : Certificate := decoded.getD 10 defaultCertificate
def half0016Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0017 : Certificate := decoded.getD 11 defaultCertificate
def half0017Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0018 : Certificate := decoded.getD 12 defaultCertificate
def half0018Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0019 : Certificate := decoded.getD 13 defaultCertificate
def half0019Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0020 : Certificate := decoded.getD 14 defaultCertificate
def half0020Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan
@[no_expose] def half0021 : Certificate := decoded.getD 15 defaultCertificate
def half0021Plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan := defaultPlan

def rows : List Entry := [
  ⟨GramData.Hexagon.Block000.half0003, GramData.Hexagon.Block000.half0003Geometry, half0003, half0003Plan⟩,
  ⟨GramData.Hexagon.Block000.half0004, GramData.Hexagon.Block000.half0004Geometry, half0004, half0004Plan⟩,
  ⟨GramData.Hexagon.Block000.half0005, GramData.Hexagon.Block000.half0005Geometry, half0005, half0005Plan⟩,
  ⟨GramData.Hexagon.Block000.half0009, GramData.Hexagon.Block000.half0009Geometry, half0009, half0009Plan⟩,
  ⟨GramData.Hexagon.Block000.half0010, GramData.Hexagon.Block000.half0010Geometry, half0010, half0010Plan⟩,
  ⟨GramData.Hexagon.Block000.half0011, GramData.Hexagon.Block000.half0011Geometry, half0011, half0011Plan⟩,
  ⟨GramData.Hexagon.Block000.half0012, GramData.Hexagon.Block000.half0012Geometry, half0012, half0012Plan⟩,
  ⟨GramData.Hexagon.Block000.half0013, GramData.Hexagon.Block000.half0013Geometry, half0013, half0013Plan⟩,
  ⟨GramData.Hexagon.Block000.half0014, GramData.Hexagon.Block000.half0014Geometry, half0014, half0014Plan⟩,
  ⟨GramData.Hexagon.Block000.half0015, GramData.Hexagon.Block000.half0015Geometry, half0015, half0015Plan⟩,
  ⟨GramData.Hexagon.Block000.half0016, GramData.Hexagon.Block000.half0016Geometry, half0016, half0016Plan⟩,
  ⟨GramData.Hexagon.Block000.half0017, GramData.Hexagon.Block000.half0017Geometry, half0017, half0017Plan⟩,
  ⟨GramData.Hexagon.Block000.half0018, GramData.Hexagon.Block000.half0018Geometry, half0018, half0018Plan⟩,
  ⟨GramData.Hexagon.Block000.half0019, GramData.Hexagon.Block000.half0019Geometry, half0019, half0019Plan⟩,
  ⟨GramData.Hexagon.Block000.half0020, GramData.Hexagon.Block000.half0020Geometry, half0020, half0020Plan⟩,
  ⟨GramData.Hexagon.Block000.half0021, GramData.Hexagon.Block000.half0021Geometry, half0021, half0021Plan⟩]

theorem checked : rows.all DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check = true := by
  native_decide

private theorem half0003_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0003, GramData.Hexagon.Block000.half0003Geometry, half0003, half0003Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨0, by decide⟩)
theorem half0003_check : check GramData.Hexagon.Block000.half0003 GramData.Hexagon.Block000.half0003Geometry half0003 = true :=
  (Bool.and_eq_true_iff.mp half0003_checked).1
theorem half0003_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0003.rows
    GramData.Hexagon.Block000.half0003Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0003Plan = true :=
  (Bool.and_eq_true_iff.mp half0003_checked).2

private theorem half0004_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0004, GramData.Hexagon.Block000.half0004Geometry, half0004, half0004Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨1, by decide⟩)
theorem half0004_check : check GramData.Hexagon.Block000.half0004 GramData.Hexagon.Block000.half0004Geometry half0004 = true :=
  (Bool.and_eq_true_iff.mp half0004_checked).1
theorem half0004_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0004.rows
    GramData.Hexagon.Block000.half0004Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0004Plan = true :=
  (Bool.and_eq_true_iff.mp half0004_checked).2

private theorem half0005_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0005, GramData.Hexagon.Block000.half0005Geometry, half0005, half0005Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨2, by decide⟩)
theorem half0005_check : check GramData.Hexagon.Block000.half0005 GramData.Hexagon.Block000.half0005Geometry half0005 = true :=
  (Bool.and_eq_true_iff.mp half0005_checked).1
theorem half0005_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0005.rows
    GramData.Hexagon.Block000.half0005Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0005Plan = true :=
  (Bool.and_eq_true_iff.mp half0005_checked).2

private theorem half0009_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0009, GramData.Hexagon.Block000.half0009Geometry, half0009, half0009Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨3, by decide⟩)
theorem half0009_check : check GramData.Hexagon.Block000.half0009 GramData.Hexagon.Block000.half0009Geometry half0009 = true :=
  (Bool.and_eq_true_iff.mp half0009_checked).1
theorem half0009_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0009.rows
    GramData.Hexagon.Block000.half0009Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0009Plan = true :=
  (Bool.and_eq_true_iff.mp half0009_checked).2

private theorem half0010_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0010, GramData.Hexagon.Block000.half0010Geometry, half0010, half0010Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨4, by decide⟩)
theorem half0010_check : check GramData.Hexagon.Block000.half0010 GramData.Hexagon.Block000.half0010Geometry half0010 = true :=
  (Bool.and_eq_true_iff.mp half0010_checked).1
theorem half0010_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0010.rows
    GramData.Hexagon.Block000.half0010Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0010Plan = true :=
  (Bool.and_eq_true_iff.mp half0010_checked).2

private theorem half0011_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0011, GramData.Hexagon.Block000.half0011Geometry, half0011, half0011Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨5, by decide⟩)
theorem half0011_check : check GramData.Hexagon.Block000.half0011 GramData.Hexagon.Block000.half0011Geometry half0011 = true :=
  (Bool.and_eq_true_iff.mp half0011_checked).1
theorem half0011_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0011.rows
    GramData.Hexagon.Block000.half0011Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0011Plan = true :=
  (Bool.and_eq_true_iff.mp half0011_checked).2

private theorem half0012_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0012, GramData.Hexagon.Block000.half0012Geometry, half0012, half0012Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨6, by decide⟩)
theorem half0012_check : check GramData.Hexagon.Block000.half0012 GramData.Hexagon.Block000.half0012Geometry half0012 = true :=
  (Bool.and_eq_true_iff.mp half0012_checked).1
theorem half0012_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0012.rows
    GramData.Hexagon.Block000.half0012Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0012Plan = true :=
  (Bool.and_eq_true_iff.mp half0012_checked).2

private theorem half0013_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0013, GramData.Hexagon.Block000.half0013Geometry, half0013, half0013Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨7, by decide⟩)
theorem half0013_check : check GramData.Hexagon.Block000.half0013 GramData.Hexagon.Block000.half0013Geometry half0013 = true :=
  (Bool.and_eq_true_iff.mp half0013_checked).1
theorem half0013_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0013.rows
    GramData.Hexagon.Block000.half0013Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0013Plan = true :=
  (Bool.and_eq_true_iff.mp half0013_checked).2

private theorem half0014_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0014, GramData.Hexagon.Block000.half0014Geometry, half0014, half0014Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨8, by decide⟩)
theorem half0014_check : check GramData.Hexagon.Block000.half0014 GramData.Hexagon.Block000.half0014Geometry half0014 = true :=
  (Bool.and_eq_true_iff.mp half0014_checked).1
theorem half0014_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0014.rows
    GramData.Hexagon.Block000.half0014Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0014Plan = true :=
  (Bool.and_eq_true_iff.mp half0014_checked).2

private theorem half0015_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0015, GramData.Hexagon.Block000.half0015Geometry, half0015, half0015Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨9, by decide⟩)
theorem half0015_check : check GramData.Hexagon.Block000.half0015 GramData.Hexagon.Block000.half0015Geometry half0015 = true :=
  (Bool.and_eq_true_iff.mp half0015_checked).1
theorem half0015_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0015.rows
    GramData.Hexagon.Block000.half0015Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0015Plan = true :=
  (Bool.and_eq_true_iff.mp half0015_checked).2

private theorem half0016_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0016, GramData.Hexagon.Block000.half0016Geometry, half0016, half0016Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨10, by decide⟩)
theorem half0016_check : check GramData.Hexagon.Block000.half0016 GramData.Hexagon.Block000.half0016Geometry half0016 = true :=
  (Bool.and_eq_true_iff.mp half0016_checked).1
theorem half0016_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0016.rows
    GramData.Hexagon.Block000.half0016Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0016Plan = true :=
  (Bool.and_eq_true_iff.mp half0016_checked).2

private theorem half0017_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0017, GramData.Hexagon.Block000.half0017Geometry, half0017, half0017Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨11, by decide⟩)
theorem half0017_check : check GramData.Hexagon.Block000.half0017 GramData.Hexagon.Block000.half0017Geometry half0017 = true :=
  (Bool.and_eq_true_iff.mp half0017_checked).1
theorem half0017_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0017.rows
    GramData.Hexagon.Block000.half0017Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0017Plan = true :=
  (Bool.and_eq_true_iff.mp half0017_checked).2

private theorem half0018_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0018, GramData.Hexagon.Block000.half0018Geometry, half0018, half0018Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨12, by decide⟩)
theorem half0018_check : check GramData.Hexagon.Block000.half0018 GramData.Hexagon.Block000.half0018Geometry half0018 = true :=
  (Bool.and_eq_true_iff.mp half0018_checked).1
theorem half0018_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0018.rows
    GramData.Hexagon.Block000.half0018Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0018Plan = true :=
  (Bool.and_eq_true_iff.mp half0018_checked).2

private theorem half0019_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0019, GramData.Hexagon.Block000.half0019Geometry, half0019, half0019Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨13, by decide⟩)
theorem half0019_check : check GramData.Hexagon.Block000.half0019 GramData.Hexagon.Block000.half0019Geometry half0019 = true :=
  (Bool.and_eq_true_iff.mp half0019_checked).1
theorem half0019_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0019.rows
    GramData.Hexagon.Block000.half0019Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0019Plan = true :=
  (Bool.and_eq_true_iff.mp half0019_checked).2

private theorem half0020_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0020, GramData.Hexagon.Block000.half0020Geometry, half0020, half0020Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨14, by decide⟩)
theorem half0020_check : check GramData.Hexagon.Block000.half0020 GramData.Hexagon.Block000.half0020Geometry half0020 = true :=
  (Bool.and_eq_true_iff.mp half0020_checked).1
theorem half0020_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0020.rows
    GramData.Hexagon.Block000.half0020Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0020Plan = true :=
  (Bool.and_eq_true_iff.mp half0020_checked).2

private theorem half0021_checked : DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Entry.check
    ⟨GramData.Hexagon.Block000.half0021, GramData.Hexagon.Block000.half0021Geometry, half0021, half0021Plan⟩ = true :=
  List.all_eq_true.mp checked _ (List.get_mem rows ⟨15, by decide⟩)
theorem half0021_check : check GramData.Hexagon.Block000.half0021 GramData.Hexagon.Block000.half0021Geometry half0021 = true :=
  (Bool.and_eq_true_iff.mp half0021_checked).1
theorem half0021_plan_check : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check GramData.Hexagon.Block000.half0021.rows
    GramData.Hexagon.Block000.half0021Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0021Plan = true :=
  (Bool.and_eq_true_iff.mp half0021_checked).2

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Block000
