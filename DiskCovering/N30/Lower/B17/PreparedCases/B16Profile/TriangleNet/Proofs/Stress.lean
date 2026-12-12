module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Codec
public import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Codec
meta import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002

@[expose] public section
set_option maxRecDepth 200000
namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Classification.SixteenProfile.Net.Stress
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Record source)
open PathNet.Classification.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
open DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows

private def accepted0 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 0 ⟨0, ""⟩),by native_decide⟩

private def accepted1 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 1 ⟨0, ""⟩),by native_decide⟩

private def accepted2 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 2 ⟨0, ""⟩),by native_decide⟩

private def accepted3 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 3 ⟨0, ""⟩),by native_decide⟩

private def accepted4 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 4 ⟨0, ""⟩),by native_decide⟩

private def accepted5 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 5 ⟨0, ""⟩),by native_decide⟩

private def accepted6 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 6 ⟨0, ""⟩),by native_decide⟩

private def accepted7 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 7 ⟨0, ""⟩),by native_decide⟩

private def accepted8 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 8 ⟨0, ""⟩),by native_decide⟩

private def accepted9 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 9 ⟨0, ""⟩),by native_decide⟩

private def accepted10 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 10 ⟨0, ""⟩),by native_decide⟩

private def accepted11 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 11 ⟨0, ""⟩),by native_decide⟩

private def accepted12 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block000.payloads.getD 12 ⟨0, ""⟩),by native_decide⟩

private def accepted13 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 0 ⟨0, ""⟩),by native_decide⟩

private def accepted14 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 1 ⟨0, ""⟩),by native_decide⟩

private def accepted15 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 2 ⟨0, ""⟩),by native_decide⟩

private def accepted16 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 3 ⟨0, ""⟩),by native_decide⟩

private def accepted17 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 4 ⟨0, ""⟩),by native_decide⟩

private def accepted18 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 5 ⟨0, ""⟩),by native_decide⟩

private def accepted19 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 6 ⟨0, ""⟩),by native_decide⟩

private def accepted20 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 7 ⟨0, ""⟩),by native_decide⟩

private def accepted21 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 8 ⟨0, ""⟩),by native_decide⟩

private def accepted22 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 9 ⟨0, ""⟩),by native_decide⟩

private def accepted23 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 10 ⟨0, ""⟩),by native_decide⟩

private def accepted24 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 11 ⟨0, ""⟩),by native_decide⟩

private def accepted25 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block001.payloads.getD 12 ⟨0, ""⟩),by native_decide⟩

private def accepted26 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 0 ⟨0, ""⟩),by native_decide⟩

private def accepted27 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 1 ⟨0, ""⟩),by native_decide⟩

private def accepted28 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 2 ⟨0, ""⟩),by native_decide⟩

private def accepted29 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 3 ⟨0, ""⟩),by native_decide⟩

private def accepted30 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 4 ⟨0, ""⟩),by native_decide⟩

private def accepted31 : {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨stressStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.StressShards.Block002.payloads.getD 5 ⟨0, ""⟩),by native_decide⟩

@[no_expose] def blocks : List {rs : List Record // rs.all (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  [accepted0, accepted1, accepted2, accepted3, accepted4, accepted5, accepted6, accepted7, accepted8, accepted9, accepted10, accepted11, accepted12, accepted13, accepted14, accepted15, accepted16, accepted17, accepted18, accepted19, accepted20, accepted21, accepted22, accepted23, accepted24, accepted25, accepted26, accepted27, accepted28, accepted29, accepted30, accepted31]
def table := Exact.Certificate.IndexedBlocks.flattenCheckedLists (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source) blocks
def labels := table.val.map DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record.k
theorem table_keys : table.val.map DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record.k=labels := rfl
theorem member {k : Nat} (h : k∈labels) : ∃ r : Record,r.k=k ∧ (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.validateRow DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source) r=true := by
  rw [←table_keys] at h
  obtain ⟨r,m,e⟩:=List.mem_map.mp h
  exact ⟨r,e,List.all_eq_true.mp table.property r m⟩

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Classification.SixteenProfile.Net.Stress
