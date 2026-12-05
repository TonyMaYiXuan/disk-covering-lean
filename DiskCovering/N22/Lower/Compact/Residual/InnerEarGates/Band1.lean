module

public import DiskCovering.N22.Lower.Compact.Tables
public import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGate
public import DiskCovering.N22.Lower.Compact.Residual.RectangleData
public import DiskCovering.N22.Lower.Compact.Data.Block002
meta import DiskCovering.N22.Lower.Compact.Tables
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Compact.Residual.InnerEarGate
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleData
meta import DiskCovering.N22.Lower.Compact.Data.Block002
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Residual.InnerEarEndpoint
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Compact.Data.Block001

@[expose] public section

namespace DiskCovering.N22.Residual.InnerEarGates.Band1

open InnerEarGate RectanglePrimitives

def dCount : ℕ := 128

def cutsDecoded : Option (Array ℚ) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray CompactTables.rational))
    [CompactPayload.band1Cuts]

def cuts : Array ℚ := cutsDecoded.getD #[]
attribute [irreducible] cutsDecoded cuts

def readBand1InnerCaps : CompactData.Reader InnerEarEndpoint.Certificate := fun c => do
  let (x, c) ← CompactTables.rational c
  let (y, c) ← CompactTables.rational c
  return (⟨x, y⟩, c)

def innerCapsDecoded : Option (Array InnerEarEndpoint.Certificate) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray readBand1InnerCaps))
    [CompactPayload.band1InnerCaps]

def innerCaps : Array InnerEarEndpoint.Certificate := innerCapsDecoded.getD #[]
attribute [irreducible] innerCapsDecoded innerCaps

def middleCodesDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 1)
    [CompactPayload.band1MiddleCodesP0]

def middleCodes : Array ℕ := middleCodesDecoded.getD #[]
attribute [irreducible] middleCodesDecoded middleCodes

def cellCodesDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 128)
    [CompactPayload.band1CellCodesP0, CompactPayload.band1CellCodesP1]

def cellCodes : Array ℕ := cellCodesDecoded.getD #[]
attribute [irreducible] cellCodesDecoded cellCodes

def ball (n : ℕ) : BallCap :=
  ⟨decide (n % 2 = 0), ((n-1)/2 : ℕ)/(1000000 : ℚ)⟩

def certificate : Certificate RectangleData.arcCount dCount where
  sLo := (1/2)
  sHi := (3/4)
  mixing := (6241/10000)
  price := (9609/10000)
  transfer := (891/2000)
  interceptF := (2079153/10000000)
  interceptA := (6136731/25000000)
  interceptB := (12300651/100000000)
  arcCut := RectangleData.arcCut
  radial := RectangleData.radial
  dCut := fun j => cuts.getD j.val 0
  inner := fun j => innerCaps.getD j.val ⟨0,-1⟩
  free := fun i => (RectangleData.pairedTail false i).ball
  middle := fun i => ball (middleCodes.getD i.val 0)
  cell := fun i j => ball (cellCodes.getD (i.val*dCount+j.val) 0)

def decoded : Bool :=
  RectangleData.decoded && cutsDecoded.isSome && innerCapsDecoded.isSome && middleCodesDecoded.isSome && cellCodesDecoded.isSome

def shapeCheck : Bool :=
  decoded && decide
  (cuts.size=dCount+1 ∧ innerCaps.size=dCount ∧
    middleCodes.size=RectangleData.arcCount ∧
    cellCodes.size=RectangleData.arcCount*dCount)

def actualCheck : Bool := shapeCheck && check certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_checked : actualCheck=true := by native_decide

theorem checked : check certificate=true := (Bool.and_eq_true_iff.mp actual_checked).2

theorem strict_budget :
    5*(certificate.interceptF : ℝ)+(certificate.interceptA : ℝ)+
      (certificate.interceptB : ℝ)-(certificate.price : ℝ)*(1-7*arcCap)<1 := by
  norm_num [certificate,arcCap]

end DiskCovering.N22.Residual.InnerEarGates.Band1
