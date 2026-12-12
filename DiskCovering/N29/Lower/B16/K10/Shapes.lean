module

public import DiskCovering.N29.Lower.B16.K10.ShapeBlocks.Group00
public import DiskCovering.N29.Lower.B16.K10.ShapeBlocks.Group01
meta import DiskCovering.N29.Lower.B16.K10.ShapeBlocks.Group00
meta import DiskCovering.N29.Lower.B16.K10.ShapeBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
abbrev ShapeBlock := Fin 45
def shapePayloads : Array DiskCovering.Exact.Certificate.CompactStream.Payload := #[ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block000.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block001.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block002.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block003.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block004.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block005.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block006.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block007.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block008.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block009.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block010.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block011.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block012.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block013.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block014.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block015.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block016.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block017.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block018.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block019.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block020.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block021.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block022.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block023.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block024.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block025.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block026.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block027.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block028.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block029.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block030.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block031.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block032.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block033.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block034.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block035.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block036.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block037.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block038.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block039.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block040.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block041.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block042.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block043.payload,
  ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block044.payload]
def shapes (b : ShapeBlock) : DiskCovering.Exact.Certificate.CompactStream.Payload :=
  shapePayloads.getD b.val ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block000.payload
def span (b : ShapeBlock) : Nat := if b.val < 44 then 72 else 45
theorem certified (b : ShapeBlock) : checkShapes (b.val*72) (span b) (shapes b)=true := by
  fin_cases b
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block000.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block001.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block002.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block003.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block004.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block005.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block006.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block007.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block008.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block009.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block010.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block011.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block012.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block013.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block014.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block015.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block016.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block017.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block018.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block019.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block020.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block021.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block022.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block023.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block024.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block025.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block026.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block027.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block028.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block029.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block030.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block031.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block032.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block033.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block034.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block035.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block036.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block037.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block038.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block039.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block040.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block041.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block042.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block043.checked
  · exact ShapeBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block044.checked
def current (i : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id) : ShapeBlock := ⟨i.val/72,by omega⟩
def atShape (i : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id) : Option (List Nat) :=
  ((DiskCovering.Exact.Certificate.CompactStream.parse (shapes (current i)) (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat))).getD [])[i.val%72]?
theorem observed (i : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id) : ∃ code,atShape i=some code ∧ shapeOK i code=true := by
  apply atShape_sound (certified (current i)) (slot:=i.val%72)
  · dsimp [current, span]; split_ifs <;> omega
  · dsimp [current];omega
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
