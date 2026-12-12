module

public import DiskCovering.N22.Lower.Residual.Compact.Tables
public import DiskCovering.N22.Lower.Residual.Compact.RectangleGate
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block000
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block001
meta import DiskCovering.N22.Lower.Residual.Compact.Tables
meta import DiskCovering.N22.Lower.Residual.Compact.RectangleGate
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block001

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.RectangleData

open DiskCovering.N22.Lower.Residual.Compact.RectangleGate DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives

def arcCount : ℕ := 1024

def arcCut (i : Fin (arcCount+1)) : ℚ := DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap*i.val/1024

def decodeAngle (n : ℕ) : AngleCap :=
  if n = 0 then ⟨true,⟨false,0⟩⟩
  else ⟨false,⟨decide (n % 2 = 0), ((n-1)/2 : ℕ)/(1000000 : ℚ)⟩⟩

def readRectangleDataRadialTable : Exact.Certificate.CompactStream.Reader RadialLower := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y⟩, c)

def radialTableDecoded : Option (Array RadialLower) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readRectangleDataRadialTable))
    [Data.CompactPayload.rectangleDataRadialTable]

def radialTable : Array RadialLower := radialTableDecoded.getD #[]
attribute [irreducible] radialTableDecoded radialTable

def readRectangleDataAuxTable : Exact.Certificate.CompactStream.Reader AuxCaps := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (z, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y, z⟩, c)

def auxTableDecoded : Option (Array AuxCaps) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readRectangleDataAuxTable))
    [Data.CompactPayload.rectangleDataAuxTable]

def auxTable : Array AuxCaps := auxTableDecoded.getD #[]
attribute [irreducible] auxTableDecoded auxTable

def radial (i : Fin arcCount) : RadialLower := radialTable.getD i.val ⟨0,0⟩

def aux (i : Fin arcCount) : AuxCaps := auxTable.getD i.val ⟨-1,-1,-1⟩

def pairedCount : ℕ := 45

def pairedCutsDecoded : Option (Array ℚ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational))
    [Data.CompactPayload.rectangleDataPairedCuts]

def pairedCuts : Array ℚ := pairedCutsDecoded.getD #[]
attribute [irreducible] pairedCutsDecoded pairedCuts

def readRectangleDataPairedResource : Exact.Certificate.CompactStream.Reader ResourceCap := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y⟩, c)

def pairedResourceDecoded : Option (Array ResourceCap) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readRectangleDataPairedResource))
    [Data.CompactPayload.rectangleDataPairedResource]

def pairedResource : Array ResourceCap := pairedResourceDecoded.getD #[]
attribute [irreducible] pairedResourceDecoded pairedResource

def pairedECellsDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 45)
    [Data.CompactPayload.rectangleDataPairedECellsP0]

def pairedECells : Array ℕ := pairedECellsDecoded.getD #[]
attribute [irreducible] pairedECellsDecoded pairedECells

def pairedETailDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.rectangleDataPairedETailP0]

def pairedETail : Array ℕ := pairedETailDecoded.getD #[]
attribute [irreducible] pairedETailDecoded pairedETail

def pairedNCellsDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 45)
    [Data.CompactPayload.rectangleDataPairedNCellsP0]

def pairedNCells : Array ℕ := pairedNCellsDecoded.getD #[]
attribute [irreducible] pairedNCellsDecoded pairedNCells

def pairedNTailDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.rectangleDataPairedNTailP0]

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
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational))
    [Data.CompactPayload.rectangleDataSmallCuts]

def smallCuts : Array ℚ := smallCutsDecoded.getD #[]
attribute [irreducible] smallCutsDecoded smallCuts

def readRectangleDataSmallResource : Exact.Certificate.CompactStream.Reader ResourceCap := fun c => do
  let (x, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  let (y, c) ← DiskCovering.N22.Lower.Residual.Compact.CompactTables.rational c
  return (⟨x, y⟩, c)

def smallResourceDecoded : Option (Array ResourceCap) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (fun p => Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readRectangleDataSmallResource))
    [Data.CompactPayload.rectangleDataSmallResource]

def smallResource : Array ResourceCap := smallResourceDecoded.getD #[]
attribute [irreducible] smallResourceDecoded smallResource

def smallECellsDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 141)
    [Data.CompactPayload.rectangleDataSmallECellsP0, Data.CompactPayload.rectangleDataSmallECellsP1]

def smallECells : Array ℕ := smallECellsDecoded.getD #[]
attribute [irreducible] smallECellsDecoded smallECells

def smallETailDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.rectangleDataSmallETailP0]

def smallETail : Array ℕ := smallETailDecoded.getD #[]
attribute [irreducible] smallETailDecoded smallETail

def smallNCellsDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 141)
    [Data.CompactPayload.rectangleDataSmallNCellsP0, Data.CompactPayload.rectangleDataSmallNCellsP1]

def smallNCells : Array ℕ := smallNCellsDecoded.getD #[]
attribute [irreducible] smallNCellsDecoded smallNCells

def smallNTailDecoded : Option (Array ℕ) :=
  DiskCovering.N22.Lower.Residual.Compact.CompactTables.collect (DiskCovering.N22.Lower.Residual.Compact.CompactTables.naturals 1)
    [Data.CompactPayload.rectangleDataSmallNTailP0]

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

end DiskCovering.N22.Lower.Residual.Compact.RectangleData
