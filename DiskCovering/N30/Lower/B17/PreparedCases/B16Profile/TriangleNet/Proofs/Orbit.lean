module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Codec
public import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Codec
meta import DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData

@[expose] public section
set_option maxRecDepth 200000
namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Classification.SixteenProfile.Net.Orbit
open PathNet.Classification.SixteenProfile.Net (Mapping validateMap)
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (source)
open PathNet.Classification.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
open DiskCovering.N30.Lower.B17.PreparedCases.FrozenRows

private def accepted0 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 0 ⟨0, ""⟩),by native_decide⟩

private def accepted1 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 1 ⟨0, ""⟩),by native_decide⟩

private def accepted2 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 2 ⟨0, ""⟩),by native_decide⟩

private def accepted3 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 3 ⟨0, ""⟩),by native_decide⟩

private def accepted4 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 4 ⟨0, ""⟩),by native_decide⟩

private def accepted5 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 5 ⟨0, ""⟩),by native_decide⟩

private def accepted6 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 6 ⟨0, ""⟩),by native_decide⟩

private def accepted7 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 7 ⟨0, ""⟩),by native_decide⟩

private def accepted8 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 8 ⟨0, ""⟩),by native_decide⟩

private def accepted9 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 9 ⟨0, ""⟩),by native_decide⟩

private def accepted10 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 10 ⟨0, ""⟩),by native_decide⟩

private def accepted11 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 11 ⟨0, ""⟩),by native_decide⟩

private def accepted12 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 12 ⟨0, ""⟩),by native_decide⟩

private def accepted13 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 13 ⟨0, ""⟩),by native_decide⟩

private def accepted14 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 14 ⟨0, ""⟩),by native_decide⟩

private def accepted15 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 15 ⟨0, ""⟩),by native_decide⟩

private def accepted16 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 16 ⟨0, ""⟩),by native_decide⟩

private def accepted17 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 17 ⟨0, ""⟩),by native_decide⟩

private def accepted18 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 18 ⟨0, ""⟩),by native_decide⟩

private def accepted19 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 19 ⟨0, ""⟩),by native_decide⟩

private def accepted20 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 20 ⟨0, ""⟩),by native_decide⟩

private def accepted21 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 21 ⟨0, ""⟩),by native_decide⟩

private def accepted22 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 22 ⟨0, ""⟩),by native_decide⟩

private def accepted23 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 23 ⟨0, ""⟩),by native_decide⟩

private def accepted24 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 24 ⟨0, ""⟩),by native_decide⟩

private def accepted25 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 25 ⟨0, ""⟩),by native_decide⟩

private def accepted26 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 26 ⟨0, ""⟩),by native_decide⟩

private def accepted27 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 27 ⟨0, ""⟩),by native_decide⟩

private def accepted28 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 28 ⟨0, ""⟩),by native_decide⟩

private def accepted29 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 29 ⟨0, ""⟩),by native_decide⟩

private def accepted30 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 30 ⟨0, ""⟩),by native_decide⟩

private def accepted31 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 31 ⟨0, ""⟩),by native_decide⟩

private def accepted32 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 32 ⟨0, ""⟩),by native_decide⟩

private def accepted33 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 33 ⟨0, ""⟩),by native_decide⟩

private def accepted34 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 34 ⟨0, ""⟩),by native_decide⟩

private def accepted35 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 35 ⟨0, ""⟩),by native_decide⟩

private def accepted36 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 36 ⟨0, ""⟩),by native_decide⟩

private def accepted37 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 37 ⟨0, ""⟩),by native_decide⟩

private def accepted38 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 38 ⟨0, ""⟩),by native_decide⟩

private def accepted39 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 39 ⟨0, ""⟩),by native_decide⟩

private def accepted40 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 40 ⟨0, ""⟩),by native_decide⟩

private def accepted41 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 41 ⟨0, ""⟩),by native_decide⟩

private def accepted42 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 42 ⟨0, ""⟩),by native_decide⟩

private def accepted43 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 43 ⟨0, ""⟩),by native_decide⟩

private def accepted44 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 44 ⟨0, ""⟩),by native_decide⟩

private def accepted45 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 45 ⟨0, ""⟩),by native_decide⟩

private def accepted46 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 46 ⟨0, ""⟩),by native_decide⟩

private def accepted47 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 47 ⟨0, ""⟩),by native_decide⟩

private def accepted48 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 48 ⟨0, ""⟩),by native_decide⟩

private def accepted49 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 49 ⟨0, ""⟩),by native_decide⟩

private def accepted50 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 50 ⟨0, ""⟩),by native_decide⟩

private def accepted51 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 51 ⟨0, ""⟩),by native_decide⟩

private def accepted52 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 52 ⟨0, ""⟩),by native_decide⟩

private def accepted53 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 53 ⟨0, ""⟩),by native_decide⟩

private def accepted54 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 54 ⟨0, ""⟩),by native_decide⟩

private def accepted55 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 55 ⟨0, ""⟩),by native_decide⟩

private def accepted56 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 56 ⟨0, ""⟩),by native_decide⟩

private def accepted57 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 57 ⟨0, ""⟩),by native_decide⟩

private def accepted58 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 58 ⟨0, ""⟩),by native_decide⟩

private def accepted59 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 59 ⟨0, ""⟩),by native_decide⟩

private def accepted60 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 60 ⟨0, ""⟩),by native_decide⟩

private def accepted61 : {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  ⟨orbitStream (DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.OrbitData.payloads.getD 61 ⟨0, ""⟩),by native_decide⟩

@[no_expose] def blocks : List {rs : List Mapping // rs.all (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source)=true} :=
  [accepted0, accepted1, accepted2, accepted3, accepted4, accepted5, accepted6, accepted7, accepted8, accepted9, accepted10, accepted11, accepted12, accepted13, accepted14, accepted15, accepted16, accepted17, accepted18, accepted19, accepted20, accepted21, accepted22, accepted23, accepted24, accepted25, accepted26, accepted27, accepted28, accepted29, accepted30, accepted31, accepted32, accepted33, accepted34, accepted35, accepted36, accepted37, accepted38, accepted39, accepted40, accepted41, accepted42, accepted43, accepted44, accepted45, accepted46, accepted47, accepted48, accepted49, accepted50, accepted51, accepted52, accepted53, accepted54, accepted55, accepted56, accepted57, accepted58, accepted59, accepted60, accepted61]
def table := Exact.Certificate.IndexedBlocks.flattenCheckedLists (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source) blocks
def labels := table.val.map PathNet.Classification.SixteenProfile.Net.Mapping.dest
theorem table_keys : table.val.map PathNet.Classification.SixteenProfile.Net.Mapping.dest=labels := rfl
theorem member {k : Nat} (h : k∈labels) : ∃ r : Mapping,r.dest=k ∧ (validateMap DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile.source) r=true := by
  rw [←table_keys] at h
  obtain ⟨r,m,e⟩:=List.mem_map.mp h
  exact ⟨r,e,List.all_eq_true.mp table.property r m⟩

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Classification.SixteenProfile.Net.Orbit
