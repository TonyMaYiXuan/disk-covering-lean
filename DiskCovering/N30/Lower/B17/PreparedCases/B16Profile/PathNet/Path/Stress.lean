module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
public import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
meta import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData

@[expose] public section
set_option maxRecDepth 200000
namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile.Net.Stress
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net (validate)
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Record source)
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows

private def accepted0 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 0 ⟨0, ""⟩),by native_decide⟩

private def accepted1 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 1 ⟨0, ""⟩),by native_decide⟩

private def accepted2 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 2 ⟨0, ""⟩),by native_decide⟩

private def accepted3 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 3 ⟨0, ""⟩),by native_decide⟩

private def accepted4 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 4 ⟨0, ""⟩),by native_decide⟩

private def accepted5 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 5 ⟨0, ""⟩),by native_decide⟩

private def accepted6 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 6 ⟨0, ""⟩),by native_decide⟩

private def accepted7 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 7 ⟨0, ""⟩),by native_decide⟩

private def accepted8 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 8 ⟨0, ""⟩),by native_decide⟩

private def accepted9 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 9 ⟨0, ""⟩),by native_decide⟩

private def accepted10 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 10 ⟨0, ""⟩),by native_decide⟩

private def accepted11 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 11 ⟨0, ""⟩),by native_decide⟩

private def accepted12 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 12 ⟨0, ""⟩),by native_decide⟩

private def accepted13 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 13 ⟨0, ""⟩),by native_decide⟩

private def accepted14 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 14 ⟨0, ""⟩),by native_decide⟩

private def accepted15 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 15 ⟨0, ""⟩),by native_decide⟩

private def accepted16 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 16 ⟨0, ""⟩),by native_decide⟩

private def accepted17 : {rs : List Record // rs.all (validate source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.StressData.payloads.getD 17 ⟨0, ""⟩),by native_decide⟩

@[no_expose] def blocks : List {rs : List Record // rs.all (validate source)=true} :=
  [accepted0, accepted1, accepted2, accepted3, accepted4, accepted5, accepted6, accepted7, accepted8, accepted9, accepted10, accepted11, accepted12, accepted13, accepted14, accepted15, accepted16, accepted17]
def table := Exact.Certificate.IndexedBlocks.flattenCheckedLists (validate source) blocks
def labels := table.val.map DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record.k
theorem table_keys : table.val.map DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record.k=labels := rfl
theorem member {k : Nat} (h : k∈labels) : ∃ r : Record,r.k=k ∧ (validate source) r=true := by
  rw [←table_keys] at h
  obtain ⟨r,m,e⟩:=List.mem_map.mp h
  exact ⟨r,e,List.all_eq_true.mp table.property r m⟩

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile.Net.Stress
