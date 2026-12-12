module

public import DiskCovering.N11.Lower.Classification.FaceTableIndex
meta import DiskCovering.N11.Lower.Classification.FaceTableIndex
public import DiskCovering.N11.Lower.Classification.CensusCertificate
meta import DiskCovering.N11.Lower.Classification.CensusCertificate
public import DiskCovering.N11.Lower.Residual.Data
meta import DiskCovering.N11.Lower.Residual.Data

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11
open Residual.ResidualGeometry

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowCaseData11 (s : CensusState11) : CaseData :=
  { boundaryCount := s.boundaryCount, interiorCount := s.interiorCount,
    orbit := s.orbit, faces := s.faces }

def mapFace11 (s : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (f : Face) : Face :=
  orderedFace (mapVertex s shift reflect swap f.1)
    (mapVertex s shift reflect swap f.2.1)
    (mapVertex s shift reflect swap f.2.2)

def transformedFaces11 (s : CensusState11) (shift : ℕ)
    (reflect swap : Bool) : List Face :=
  canonicalFaces (s.faces.map (mapFace11 s shift reflect swap))

def transformedCaseData11 (s : CensusState11) (shift : ℕ)
    (reflect swap : Bool) : CaseData :=
  { boundaryCount := s.boundaryCount, interiorCount := s.interiorCount,
    orbit := s.orbit, faces := transformedFaces11 s shift reflect swap }

def anchorMap11 (s : CensusState11) (shift : ℕ) (reflect : Bool)
    (v : ℕ) : ℕ :=
  if reflect then mapBoundary s.boundaryCount shift true (v + 1)
  else mapBoundary s.boundaryCount shift false v

def nodeMap11 (s : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (v : ℕ) : ℕ :=
  if v < s.boundaryCount then
    anchorMap11 s shift reflect v
  else if v < 2 * s.boundaryCount + s.interiorCount then
    s.boundaryCount + mapVertex s shift reflect swap (v - s.boundaryCount)
  else
    let k := v - (2 * s.boundaryCount + s.interiorCount)
    match s.faces[k]? with
    | none => v
    | some f =>
        2 * s.boundaryCount + s.interiorCount +
          indexOfFace (mapFace11 s shift reflect swap f)
            (transformedFaces11 s shift reflect swap)

def edgeMap11 (s : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (e : Edge) : Edge :=
  (nodeMap11 s shift reflect swap e.1,
    nodeMap11 s shift reflect swap e.2)

def edgeTransportCheck11 (s : CensusState11) (shift : ℕ)
    (reflect swap : Bool) : Bool :=
  (completeEdges (rowCaseData11 s)).all (fun e =>
    decide (edgeMap11 s shift reflect swap e ∈
      completeEdges (transformedCaseData11 s shift reflect swap)))

def rowTransportCheck11 (s : CensusState11) : Bool :=
  (List.range s.boundaryCount).all (fun shift =>
    [false, true].all (fun reflect =>
      [false, true].all (fun swap =>
        edgeTransportCheck11 s shift reflect swap)))

def rowsTransportCheck11 (rows : Array CensusState11) : Bool :=
  rows.toList.all rowTransportCheck11

theorem rows92_transportCheck11 :
    rowsTransportCheck11 actualCensus11.rows92 = true := by
  native_decide

theorem rows101_transportCheck11 :
    rowsTransportCheck11 actualCensus11.rows101 = true := by
  native_decide

end
end DiskCovering.N11.Lower.Classification.ProofTasks
