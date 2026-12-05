module

public import DiskCovering.N13.Lower.Forest.ForceBounds
public import DiskCovering.N13.Lower.Forest.Block000
public import DiskCovering.N13.Lower.Forest.Block001
public import DiskCovering.N13.Lower.Forest.Block002
public import DiskCovering.N13.Lower.Forest.Block003
public import DiskCovering.N13.Lower.Forest.Block004
public import DiskCovering.N13.Lower.Forest.Block005
public import DiskCovering.N13.Lower.Forest.Block006
public import DiskCovering.N13.Lower.Forest.Block007
public import DiskCovering.N13.Lower.Forest.Block008
public import DiskCovering.N13.Lower.Forest.Block009
public import DiskCovering.N13.Lower.Forest.Block010
public import DiskCovering.N13.Lower.Forest.Block011
public import DiskCovering.N13.Lower.Forest.Block012
public import DiskCovering.N13.Lower.Forest.Block013
public import DiskCovering.N13.Lower.Forest.Block014
public import DiskCovering.N13.Lower.Forest.Block015
public import DiskCovering.N13.Lower.Forest.Block016
public import DiskCovering.N13.Lower.Forest.Block017
public import DiskCovering.N13.Lower.Forest.Block018
public import DiskCovering.N13.Lower.Forest.Block019
public import DiskCovering.N13.Lower.Forest.Block020
public import DiskCovering.N13.Lower.Forest.Block021
public import DiskCovering.N13.Lower.Forest.Block022
public import DiskCovering.N13.Lower.Forest.Block023
public import DiskCovering.N13.Lower.Forest.Block024
public import DiskCovering.N13.Lower.Forest.Block025
public import DiskCovering.N13.Lower.Forest.Block026
public import DiskCovering.N13.Lower.Forest.Block027
public import DiskCovering.N13.Lower.Forest.Block028
public import DiskCovering.N13.Lower.Forest.Block029
public import DiskCovering.N13.Lower.Forest.Block030
public import DiskCovering.N13.Lower.Forest.Block031
public import DiskCovering.N13.Lower.Forest.Block032
public import DiskCovering.N13.Lower.Forest.Block033
public import DiskCovering.N13.Lower.Forest.Block034
public import DiskCovering.N13.Lower.Forest.Block035
public import DiskCovering.N13.Lower.Forest.Block036
public import DiskCovering.N13.Lower.Forest.Block037
public import DiskCovering.N13.Lower.Forest.Block038
public import DiskCovering.N13.Lower.Forest.Block039

@[expose] public section

namespace DiskCovering.N13.Lower.Forest

def blocks : List (DiskCovering.CompactData.Payload × Nat) := [
  (Block000.payload, 81),
  (Block001.payload, 88),
  (Block002.payload, 80),
  (Block003.payload, 86),
  (Block004.payload, 92),
  (Block005.payload, 88),
  (Block006.payload, 89),
  (Block007.payload, 82),
  (Block008.payload, 84),
  (Block009.payload, 80),
  (Block010.payload, 81),
  (Block011.payload, 80),
  (Block012.payload, 80),
  (Block013.payload, 81),
  (Block014.payload, 80),
  (Block015.payload, 81),
  (Block016.payload, 80),
  (Block017.payload, 82),
  (Block018.payload, 80),
  (Block019.payload, 80),
  (Block020.payload, 80),
  (Block021.payload, 80),
  (Block022.payload, 80),
  (Block023.payload, 79),
  (Block024.payload, 81),
  (Block025.payload, 79),
  (Block026.payload, 80),
  (Block027.payload, 80),
  (Block028.payload, 80),
  (Block029.payload, 79),
  (Block030.payload, 80),
  (Block031.payload, 79),
  (Block032.payload, 80),
  (Block033.payload, 79),
  (Block034.payload, 81),
  (Block035.payload, 80),
  (Block036.payload, 79),
  (Block037.payload, 79),
  (Block038.payload, 80),
  (Block039.payload, 80)]

theorem each_block_checked : ∀ p ∈ blocks, checkBlock p.1 p.2 = true := by
  intro p hp
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Block000.accepted
  · exact Block001.accepted
  · exact Block002.accepted
  · exact Block003.accepted
  · exact Block004.accepted
  · exact Block005.accepted
  · exact Block006.accepted
  · exact Block007.accepted
  · exact Block008.accepted
  · exact Block009.accepted
  · exact Block010.accepted
  · exact Block011.accepted
  · exact Block012.accepted
  · exact Block013.accepted
  · exact Block014.accepted
  · exact Block015.accepted
  · exact Block016.accepted
  · exact Block017.accepted
  · exact Block018.accepted
  · exact Block019.accepted
  · exact Block020.accepted
  · exact Block021.accepted
  · exact Block022.accepted
  · exact Block023.accepted
  · exact Block024.accepted
  · exact Block025.accepted
  · exact Block026.accepted
  · exact Block027.accepted
  · exact Block028.accepted
  · exact Block029.accepted
  · exact Block030.accepted
  · exact Block031.accepted
  · exact Block032.accepted
  · exact Block033.accepted
  · exact Block034.accepted
  · exact Block035.accepted
  · exact Block036.accepted
  · exact Block037.accepted
  · exact Block038.accepted
  · exact Block039.accepted

end DiskCovering.N13.Lower.Forest
