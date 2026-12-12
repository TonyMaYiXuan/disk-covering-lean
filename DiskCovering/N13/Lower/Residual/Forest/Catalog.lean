module

public import DiskCovering.N13.Lower.Residual.Forest.ForceBounds
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block000
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block001
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block002
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block003
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block004
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block005
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block006
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block007
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block008
public import DiskCovering.N13.Lower.Residual.Forest.Blocks.Block009

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest

def blocks : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) := [
  (Blocks.Block000.payload, 325),
  (Blocks.Block001.payload, 325),
  (Blocks.Block002.payload, 325),
  (Blocks.Block003.payload, 325),
  (Blocks.Block004.payload, 325),
  (Blocks.Block005.payload, 325),
  (Blocks.Block006.payload, 325),
  (Blocks.Block007.payload, 325),
  (Blocks.Block008.payload, 325),
  (Blocks.Block009.payload, 325)]

theorem each_block_checked : ∀ p ∈ blocks, checkBlock p.1 p.2 = true := by
  intro p hp
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Blocks.Block000.accepted
  · exact Blocks.Block001.accepted
  · exact Blocks.Block002.accepted
  · exact Blocks.Block003.accepted
  · exact Blocks.Block004.accepted
  · exact Blocks.Block005.accepted
  · exact Blocks.Block006.accepted
  · exact Blocks.Block007.accepted
  · exact Blocks.Block008.accepted
  · exact Blocks.Block009.accepted

end DiskCovering.N13.Lower.Residual.Forest
