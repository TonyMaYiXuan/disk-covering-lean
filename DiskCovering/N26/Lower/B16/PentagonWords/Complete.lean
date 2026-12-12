module

public import DiskCovering.N26.Lower.B16.PentagonWords.Catalog
public import DiskCovering.N26.Lower.B16.HardPairs.Catalog
meta import DiskCovering.N26.Lower.B16.PentagonWords.Catalog
meta import DiskCovering.N26.Lower.B16.HardPairs.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Ring.Residual.B16Ring UncappedWords.Residual.B16UncappedWords

def explicitWords := UncappedWords.Residual.B16UncappedWords.closedWords ++ words

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem hard_faces : hardPairs.all (fun p => HardPairs.Residual.B16HardPairs.covers (model p.1 p.2))=true := by
  native_decide

/-- Every one of the 49 named nonuniform ordinary eight-shell words is
excluded for every labeled central filling and both orders of its two true
deep sites. The terminal works on the same covering map that chose the cut. -/
theorem actual_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) : word D A hb cut∉explicitWords := by
  intro mem
  rcases List.mem_append.mp mem with simple|nontrivial
  · exact UncappedWords.Residual.B16UncappedWords.actual_excluded D A hb cut s8 ten full uncap cap simple
  have pair := tabled D A hb cut s8 ten full uncap cap nontrivial
  have hit := List.all_eq_true.mp hard_faces _ pair
  let fs := model (word D A hb cut) (centralCode D A hb cut)
  have net : ∀f∈fs,f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++ fanFaces D A hb full cut := by
    intro f h
    rcases List.mem_append.mp h with inner|outer
    · exact List.mem_append_left _ (by simpa only [pins_eq] using inner)
    · exact List.mem_append_right _ (ordinary_real D A hb full uncap cut f outer)
  obtain ⟨T⟩ := full_face_realization D A hb full cut (by omega) net
  exact HardPairs.Residual.B16HardPairs.excludes hm cap T hit

end DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
