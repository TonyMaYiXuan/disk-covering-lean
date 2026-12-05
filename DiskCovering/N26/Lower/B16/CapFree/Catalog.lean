module

public import DiskCovering.N26.Lower.Residual.Blocks.Block000

@[expose] public section

namespace DiskCovering.N26.Residual.B16CapFree
open Candidate B16Ring Classification Classification.ActualCentral UnitDiskVoronoi CentralRootBlock TwoLayerBoundaryCount

structure Accepted where
  code : CompactData.Payload
  checked : valid code=true

def blocks : List Accepted := [
  ⟨Block000.code,Block000.passed⟩,
  ⟨Block001.code,Block001.passed⟩]

def words : List (List Nat) := blocks.flatMap fun b => (entries b.code).map Entry.word

theorem actual_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (small : A.rim.size≤10) (cut : Fin A.rim.size) (cap : R≤workingUpper) :
    B16Ring.word D A hb cut∉words := by
  intro h
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨e,mem,equal⟩ := List.mem_map.mp h
  exact sound D A hb full uncap small cut cap e (valid_entry b.code b.checked e mem) equal

end DiskCovering.N26.Residual.B16CapFree
