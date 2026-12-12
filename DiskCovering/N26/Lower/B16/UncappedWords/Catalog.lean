module

public import DiskCovering.N26.Lower.B16.UncappedWords.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B16.UncappedWords.Residual.B16UncappedWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

def programs : List (Subtype (fun code : Exact.Certificate.CompactStream.Payload => programCheck absoluteCodes code=true)) := [
  ⟨Block001.code,Block001.checked⟩,
  ⟨Block002.code,Block002.checked⟩,
  ⟨Block003.code,Block003.checked⟩,
  ⟨Block004.code,Block004.checked⟩,
  ⟨Block005.code,Block005.checked⟩,
  ⟨Block006.code,Block006.checked⟩,
  ⟨Block007.code,Block007.checked⟩,
  ⟨Block008.code,Block008.checked⟩,
  ⟨Block009.code,Block009.checked⟩,
  ⟨Block010.code,Block010.checked⟩,
  ⟨Block011.code,Block011.checked⟩,
  ⟨Block012.code,Block012.checked⟩,
  ⟨Block013.code,Block013.checked⟩,
  ⟨Block014.code,Block014.checked⟩,
  ⟨Block015.code,Block015.checked⟩,
  ⟨Block016.code,Block016.checked⟩,
  ⟨Block017.code,Block017.checked⟩,
  ⟨Block018.code,Block018.checked⟩,
  ⟨Block019.code,Block019.checked⟩,
  ⟨Block020.code,Block020.checked⟩,
  ⟨Block021.code,Block021.checked⟩,
  ⟨Block022.code,Block022.checked⟩,
  ⟨Block023.code,Block023.checked⟩,
  ⟨Block024.code,Block024.checked⟩,
  ⟨Block025.code,Block025.checked⟩,
  ⟨Block026.code,Block026.checked⟩,
  ⟨Block027.code,Block027.checked⟩,
  ⟨Block028.code,Block028.checked⟩,
  ⟨Block029.code,Block029.checked⟩,
  ⟨Block030.code,Block030.checked⟩,
  ⟨Block031.code,Block031.checked⟩,
  ⟨Block032.code,Block032.checked⟩,
  ⟨Block033.code,Block033.checked⟩]

def closedWords := programs.filterMap (fun p => (readProgram p.val).map Program.word)

theorem actual_excluded {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hb : D.B=16)
    (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root).card=10)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (uncap : IsEmpty (Classification.ActualCentral.OwnerFace D.center)) (cap : R≤workingUpper) :
    Ring.Residual.B16Ring.word D A hb cut∉closedWords := by
  intro hit
  obtain ⟨p,_,found⟩ := List.mem_filterMap.mp hit
  cases eq : readProgram p.val with
  | none => simp [eq] at found
  | some g =>
    have word : g.word=Ring.Residual.B16Ring.word D A hb cut := by simpa only [eq,Option.map_some,Option.some.injEq] using found
    exact sound D A hb cut s8 ten full uncap cap g word absoluteCodes
      (in_domain (Ring.Residual.B16Ring.eight_shape_at D A hb cut s8 ten full)) (read_valid absoluteCodes p.val p.property eq)

end DiskCovering.N26.Lower.B16.UncappedWords.Residual.B16UncappedWords
