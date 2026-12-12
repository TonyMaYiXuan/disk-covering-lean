module

public import DiskCovering.N29.Lower.B16.K10.JointBlocks.Group00
public import DiskCovering.N29.Lower.B16.K10.JointBlocks.Group01
public import DiskCovering.N29.Lower.B16.K10.JointBlocks.Group02
public import DiskCovering.N29.Lower.B16.K10.JointBlocks.Group03
public import DiskCovering.N29.Lower.B16.K10.JointBlocks.Group04

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint
abbrev blockCount := 27
abbrev Block := Fin blockCount
def payloadArray : Array DiskCovering.Exact.Certificate.CompactStream.Payload := #[
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block000.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block001.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block002.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block003.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block004.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block005.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block006.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block007.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block008.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block009.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block010.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block011.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block012.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block013.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block014.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block015.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block016.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block017.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block018.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block019.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block020.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block021.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block022.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block023.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block024.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block025.payload,
  JointBlocks.Classification.SixteenRingCore.TenJoint.Block026.payload]
def payload (b : Block) : DiskCovering.Exact.Certificate.CompactStream.Payload := payloadArray[b.val]'(by exact b.isLt)
def sizeArray : Array Nat := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48]
def size (b : Block) : Nat := sizeArray[b.val]'(by exact b.isLt)
theorem checks (b : Block) : checkBlock (payload b) (size b) = true := by
  fin_cases b
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block000.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block001.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block002.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block003.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block004.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block005.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block006.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block007.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block008.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block009.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block010.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block011.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block012.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block013.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block014.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block015.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block016.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block017.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block018.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block019.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block020.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block021.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block022.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block023.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block024.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block025.checked
  · exact JointBlocks.Classification.SixteenRingCore.TenJoint.Block026.checked

theorem reject (b : Block) {rows : List Row} (decoded : DiskCovering.Exact.Certificate.CompactStream.parse (payload b) readRows = some rows)
    {row : Row} (mem : row ∈ rows) {z : Node → Point} {r : ℝ} (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ))
    (geometry : Placement row z r) : False :=
  exclude_of_block (checks b) decoded mem hr cap geometry
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint
