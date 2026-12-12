module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group01
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group02
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group03
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group04
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group05
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group06
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group07
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group08
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group00
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group01
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group02
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group03
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group04
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group05
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group06
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group07
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Group08

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks
open DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

def chunkSize : Nat := 6
def banks : List (List Spec):=[Block000.specs,Block001.specs,Block002.specs,Block003.specs,Block004.specs,Block005.specs,Block006.specs,Block007.specs,Block008.specs,Block009.specs,Block010.specs,Block011.specs,Block012.specs,Block013.specs,Block014.specs,Block015.specs,Block016.specs,Block017.specs,Block018.specs,Block019.specs,Block020.specs,Block021.specs,Block022.specs,Block023.specs,Block024.specs,Block025.specs,Block026.specs,Block027.specs,Block028.specs,Block029.specs,Block030.specs,Block031.specs,Block032.specs,Block033.specs,Block034.specs,Block035.specs,Block036.specs,Block037.specs,Block038.specs,Block039.specs,Block040.specs,Block041.specs,Block042.specs,Block043.specs,Block044.specs]

theorem accepted {g : List Spec} (h : g∈banks) : g.all checked=true := by
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact Block040.accepted
  · exact Block041.accepted
  · exact Block042.accepted
  · exact Block043.accepted
  · exact Block044.accepted

private theorem domains : (banks.flatten.map Router.Spec.word).mergeSort (fun x y=>decide (x≤y))=
    (DiskCovering.N28.Lower.B16.LowDegree.RingDomain.remaining 11).mergeSort (fun x y=>decide (x≤y)) := by native_decide

theorem at_word {w : List Nat} (h : w∈DiskCovering.N28.Lower.B16.LowDegree.RingDomain.remaining 11) : ∃ s∈banks.flatten,s.word=w := by
  apply List.mem_map.mp
  apply List.mem_mergeSort.mp
  rw [domains]
  exact List.mem_mergeSort.mpr h

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks
