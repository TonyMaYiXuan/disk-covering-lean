module

public import DiskCovering.N22.Lower.Compact.Tables
public import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
public import DiskCovering.N22.Lower.Compact.Data.Block000
public import DiskCovering.N22.Lower.Compact.Data.Block001
meta import DiskCovering.N22.Lower.Compact.Tables
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Compact.Data.Block001
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives

@[expose] public section

namespace DiskCovering.N22.Residual.RectangleData

open RectangleGate RectanglePrimitives

def arcCount : ℕ := 1024

def arcCut (i : Fin (arcCount+1)) : ℚ := ScalarPointCertificate.rationalCap*i.val/1024

def decodeAngle (n : ℕ) : AngleCap :=
  if n = 0 then ⟨true,⟨false,0⟩⟩
  else ⟨false,⟨decide (n % 2 = 0), ((n-1)/2 : ℕ)/(1000000 : ℚ)⟩⟩

def readRectangleDataRadialTable : CompactData.Reader RadialLower := fun c => do
  let (x, c) ← CompactTables.rational c
  let (y, c) ← CompactTables.rational c
  return (⟨x, y⟩, c)

def radialTableDecoded : Option (Array RadialLower) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray readRectangleDataRadialTable))
    [CompactPayload.rectangleDataRadialTable]

def radialTable : Array RadialLower := radialTableDecoded.getD #[]
attribute [irreducible] radialTableDecoded radialTable

def readRectangleDataAuxTable : CompactData.Reader AuxCaps := fun c => do
  let (x, c) ← CompactTables.rational c
  let (y, c) ← CompactTables.rational c
  let (z, c) ← CompactTables.rational c
  return (⟨x, y, z⟩, c)

def auxTableDecoded : Option (Array AuxCaps) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray readRectangleDataAuxTable))
    [CompactPayload.rectangleDataAuxTable]

def auxTable : Array AuxCaps := auxTableDecoded.getD #[]
attribute [irreducible] auxTableDecoded auxTable

def radial (i : Fin arcCount) : RadialLower := radialTable.getD i.val ⟨0,0⟩

def aux (i : Fin arcCount) : AuxCaps := auxTable.getD i.val ⟨-1,-1,-1⟩

def pairedCount : ℕ := 45

def pairedCutsDecoded : Option (Array ℚ) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray CompactTables.rational))
    [CompactPayload.rectangleDataPairedCuts]

def pairedCuts : Array ℚ := pairedCutsDecoded.getD #[]
attribute [irreducible] pairedCutsDecoded pairedCuts

def readRectangleDataPairedResource : CompactData.Reader ResourceCap := fun c => do
  let (x, c) ← CompactTables.rational c
  let (y, c) ← CompactTables.rational c
  return (⟨x, y⟩, c)

def pairedResourceDecoded : Option (Array ResourceCap) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray readRectangleDataPairedResource))
    [CompactPayload.rectangleDataPairedResource]

def pairedResource : Array ResourceCap := pairedResourceDecoded.getD #[]
attribute [irreducible] pairedResourceDecoded pairedResource

def pairedECellsDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 45)
    [CompactPayload.rectangleDataPairedECellsP0]

def pairedECells : Array ℕ := pairedECellsDecoded.getD #[]
attribute [irreducible] pairedECellsDecoded pairedECells

def pairedETailDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 1)
    [CompactPayload.rectangleDataPairedETailP0]

def pairedETail : Array ℕ := pairedETailDecoded.getD #[]
attribute [irreducible] pairedETailDecoded pairedETail

def pairedNCellsDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 45)
    [CompactPayload.rectangleDataPairedNCellsP0]

def pairedNCells : Array ℕ := pairedNCellsDecoded.getD #[]
attribute [irreducible] pairedNCellsDecoded pairedNCells

def pairedNTailDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 1)
    [CompactPayload.rectangleDataPairedNTailP0]

def pairedNTail : Array ℕ := pairedNTailDecoded.getD #[]
attribute [irreducible] pairedNTailDecoded pairedNTail

def pairedCut (j : Fin (pairedCount+1)) : ℚ := pairedCuts.getD j.val 0

def pairedResourceCap (j : Fin pairedCount) : ResourceCap := pairedResource.getD j.val ⟨-1,-1⟩

def pairedCell (lens : Bool) (i : Fin arcCount) (j : Fin pairedCount) : AngleCap :=
  decodeAngle ((if lens then pairedNCells else pairedECells).getD (i.val*45+j.val) 0)

def pairedTail (lens : Bool) (i : Fin arcCount) : AngleCap :=
  decodeAngle ((if lens then pairedNTail else pairedETail).getD i.val 0)

def smallCount : ℕ := 141

def smallCutsDecoded : Option (Array ℚ) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray CompactTables.rational))
    [CompactPayload.rectangleDataSmallCuts]

def smallCuts : Array ℚ := smallCutsDecoded.getD #[]
attribute [irreducible] smallCutsDecoded smallCuts

def readRectangleDataSmallResource : CompactData.Reader ResourceCap := fun c => do
  let (x, c) ← CompactTables.rational c
  let (y, c) ← CompactTables.rational c
  return (⟨x, y⟩, c)

def smallResourceDecoded : Option (Array ResourceCap) :=
  CompactTables.collect (fun p => CompactData.parse p (CompactData.readArray readRectangleDataSmallResource))
    [CompactPayload.rectangleDataSmallResource]

def smallResource : Array ResourceCap := smallResourceDecoded.getD #[]
attribute [irreducible] smallResourceDecoded smallResource

def smallECellsDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 141)
    [CompactPayload.rectangleDataSmallECellsP0, CompactPayload.rectangleDataSmallECellsP1]

def smallECells : Array ℕ := smallECellsDecoded.getD #[]
attribute [irreducible] smallECellsDecoded smallECells

def smallETailDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 1)
    [CompactPayload.rectangleDataSmallETailP0]

def smallETail : Array ℕ := smallETailDecoded.getD #[]
attribute [irreducible] smallETailDecoded smallETail

def smallNCellsDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 141)
    [CompactPayload.rectangleDataSmallNCellsP0, CompactPayload.rectangleDataSmallNCellsP1]

def smallNCells : Array ℕ := smallNCellsDecoded.getD #[]
attribute [irreducible] smallNCellsDecoded smallNCells

def smallNTailDecoded : Option (Array ℕ) :=
  CompactTables.collect (CompactTables.naturals 1)
    [CompactPayload.rectangleDataSmallNTailP0]

def smallNTail : Array ℕ := smallNTailDecoded.getD #[]
attribute [irreducible] smallNTailDecoded smallNTail

def smallCut (j : Fin (smallCount+1)) : ℚ := smallCuts.getD j.val 0

def smallResourceCap (j : Fin smallCount) : ResourceCap := smallResource.getD j.val ⟨-1,-1⟩

def smallCell (lens : Bool) (i : Fin arcCount) (j : Fin smallCount) : AngleCap :=
  decodeAngle ((if lens then smallNCells else smallECells).getD (i.val*141+j.val) 0)

def smallTail (lens : Bool) (i : Fin arcCount) : AngleCap :=
  decodeAngle ((if lens then smallNTail else smallETail).getD i.val 0)

def decoded : Bool :=
  radialTableDecoded.isSome && auxTableDecoded.isSome && pairedCutsDecoded.isSome && pairedResourceDecoded.isSome && pairedECellsDecoded.isSome && pairedETailDecoded.isSome && pairedNCellsDecoded.isSome && pairedNTailDecoded.isSome && smallCutsDecoded.isSome && smallResourceDecoded.isSome && smallECellsDecoded.isSome && smallETailDecoded.isSome && smallNCellsDecoded.isSome && smallNTailDecoded.isSome

def shapeCheck : Bool :=
  decoded && decide (radialTable.size = arcCount ∧
  auxTable.size = arcCount ∧
  pairedCuts.size = pairedCount+1 ∧
  pairedResource.size = pairedCount ∧
  pairedECells.size = arcCount*pairedCount ∧
  pairedNCells.size = arcCount*pairedCount ∧
  pairedETail.size = arcCount ∧
  pairedNTail.size = arcCount ∧
  smallCuts.size = smallCount+1 ∧
  smallResource.size = smallCount ∧
  smallECells.size = arcCount*smallCount ∧
  smallNCells.size = arcCount*smallCount ∧
  smallETail.size = arcCount ∧
  smallNTail.size = arcCount)

theorem shape_checked : shapeCheck = true := by native_decide

end DiskCovering.N22.Residual.RectangleData
