module

public import DiskCovering.N22.Lower.Residual.Compact.Tables
public import DiskCovering.N22.Lower.Residual.Compact.RectangleGate
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
public import DiskCovering.N22.Lower.Residual.Compact.RectangleData
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block004
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block005
meta import DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
meta import DiskCovering.N22.Lower.Residual.Compact.RectangleData
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block004
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block005

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band3

open DiskCovering.N22.Lower.Residual.Compact.InnerEarGate DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives

def dCount : ℕ := 176

def cutsDecoded : Option (Array ℚ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational))
    [Data.CompactPayload.band3Cuts]

def cuts : Array ℚ := cutsDecoded.getD #[]
attribute [irreducible] cutsDecoded cuts

def readBand3InnerCaps : Exact.Certificate.CompactStream.Reader DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y⟩, c)

def innerCapsDecoded : Option (Array DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readBand3InnerCaps))
    [Data.CompactPayload.band3InnerCaps]

def innerCaps : Array DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate := innerCapsDecoded.getD #[]
attribute [irreducible] innerCapsDecoded innerCaps

def middleCodesDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.band3MiddleCodesP0]

def middleCodes : Array ℕ := middleCodesDecoded.getD #[]
attribute [irreducible] middleCodesDecoded middleCodes

def cellCodesDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 176)
    [Data.CompactPayload.band3CellCodesP0, Data.CompactPayload.band3CellCodesP1, Data.CompactPayload.band3CellCodesP2]

def cellCodes : Array ℕ := cellCodesDecoded.getD #[]
attribute [irreducible] cellCodesDecoded cellCodes

def ball (n : ℕ) : BallCap :=
  ⟨decide (n % 2 = 0), ((n-1)/2 : ℕ)/(1000000 : ℚ)⟩

def certificate : Certificate DiskCovering.N22.Lower.Residual.Compact.RectangleData.arcCount dCount where
  sLo := 1
  sHi := (5/4)
  mixing := (4997/10000)
  price := (8857/10000)
  transfer := (5141/10000)
  interceptF := (10154013/50000000)
  interceptA := (5302899/20000000)
  interceptB := (1215181/12500000)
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

end DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band3
