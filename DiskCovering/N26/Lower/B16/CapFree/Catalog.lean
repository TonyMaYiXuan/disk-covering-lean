module

public import DiskCovering.N26.Lower.Residual.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapFree.Residual.B16CapFree
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Candidate Ring.Residual.B16Ring DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Accepted where
  code : Exact.Certificate.CompactStream.Payload
  checked : valid code=true

def blocks : List Accepted := [
  ⟨DiskCovering.N26.Lower.Residual.B16CapFree.Block000.code,DiskCovering.N26.Lower.Residual.B16CapFree.Block000.passed⟩,
  ⟨DiskCovering.N26.Lower.Residual.B16CapFree.Block001.code,DiskCovering.N26.Lower.Residual.B16CapFree.Block001.passed⟩]

def words : List (List Nat) := blocks.flatMap fun b => (entries b.code).map Entry.word

theorem actual_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (small : A.rim.size≤10) (cut : Fin A.rim.size) (cap : R≤workingUpper) :
    Ring.Residual.B16Ring.word D A hb cut∉words := by
  intro h
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨e,mem,equal⟩ := List.mem_map.mp h
  exact sound D A hb full uncap small cut cap e (valid_entry b.code b.checked e mem) equal

end DiskCovering.N26.Lower.B16.CapFree.Residual.B16CapFree
