module

public import DiskCovering.N22.Lower.Residual.Compact.Tables
public import DiskCovering.N22.Lower.Residual.Compact.RectangleGate
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
public import DiskCovering.N22.Lower.Residual.Compact.RectangleData
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block002
meta import DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
meta import DiskCovering.N22.Lower.Residual.Compact.RectangleData
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block002

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band1

open DiskCovering.N22.Lower.Residual.Compact.InnerEarGate DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives

def dCount : ℕ := 128

def cutsDecoded : Option (Array ℚ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational))
    [Data.CompactPayload.band1Cuts]

def cuts : Array ℚ := cutsDecoded.getD #[]
attribute [irreducible] cutsDecoded cuts

def readBand1InnerCaps : Exact.Certificate.CompactStream.Reader DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y⟩, c)

def innerCapsDecoded : Option (Array DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readBand1InnerCaps))
    [Data.CompactPayload.band1InnerCaps]

def innerCaps : Array DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate := innerCapsDecoded.getD #[]
attribute [irreducible] innerCapsDecoded innerCaps

def middleCodesDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.band1MiddleCodesP0]

def middleCodes : Array ℕ := middleCodesDecoded.getD #[]
attribute [irreducible] middleCodesDecoded middleCodes

def cellCodesDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 128)
    [Data.CompactPayload.band1CellCodesP0, Data.CompactPayload.band1CellCodesP1]

def cellCodes : Array ℕ := cellCodesDecoded.getD #[]
attribute [irreducible] cellCodesDecoded cellCodes

def ball (n : ℕ) : BallCap :=
  ⟨decide (n % 2 = 0), ((n-1)/2 : ℕ)/(1000000 : ℚ)⟩

def certificate : Certificate DiskCovering.N22.Lower.Residual.Compact.RectangleData.arcCount dCount where
  sLo := (1/2)
  sHi := (3/4)
  mixing := (6241/10000)
  price := (9609/10000)
  transfer := (891/2000)
  interceptF := (2079153/10000000)
  interceptA := (6136731/25000000)
  interceptB := (12300651/100000000)
  arcCut := DiskCovering.N22.Lower.Residual.Compact.RectangleData.arcCut
  radial := DiskCovering.N22.Lower.Residual.Compact.RectangleData.radial
  dCut := fun j => cuts.getD j.val 0
  inner := fun j => innerCaps.getD j.val ⟨0,-1⟩
  free := fun i => (DiskCovering.N22.Lower.Residual.Compact.RectangleData.pairedTail false i).ball
  middle := fun i => ball (middleCodes.getD i.val 0)
  cell := fun i j => ball (cellCodes.getD (i.val*dCount+j.val) 0)

def decoded : Bool :=
  DiskCovering.N22.Lower.Residual.Compact.RectangleData.decoded && cutsDecoded.isSome && innerCapsDecoded.isSome && middleCodesDecoded.isSome && cellCodesDecoded.isSome

def shapeCheck : Bool :=
  decoded && decide
  (cuts.size=dCount+1 ∧ innerCaps.size=dCount ∧
    middleCodes.size=DiskCovering.N22.Lower.Residual.Compact.RectangleData.arcCount ∧
    cellCodes.size=DiskCovering.N22.Lower.Residual.Compact.RectangleData.arcCount*dCount)

def actualCheck : Bool := shapeCheck && check certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_checked : actualCheck=true := by native_decide

theorem checked : check certificate=true := (Bool.and_eq_true_iff.mp actual_checked).2

theorem strict_budget :
    5*(certificate.interceptF : ℝ)+(certificate.interceptA : ℝ)+
      (certificate.interceptB : ℝ)-(certificate.price : ℝ)*(1-7*arcCap)<1 := by
  norm_num [certificate,arcCap]

end DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band1
