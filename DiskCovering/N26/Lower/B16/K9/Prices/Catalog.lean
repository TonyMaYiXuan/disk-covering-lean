module

public import DiskCovering.N26.Lower.B16.K9.Prices.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Prices.Blocks.Block001

@[expose] public section

namespace DiskCovering.N26.Residual.B16NinePrices
open Classification Classification.Uniform Classification.ActualCentral B16Ring Candidate
open CentralRootBlock TwoLayerBoundaryCount

structure Block where
  code : CompactData.Payload
  accept : checked code=true

def blocks : List Block := [
  ⟨Block000.code,Block000.accepted⟩,
  ⟨Block001.code,Block001.accepted⟩]

def catalog := blocks.flatMap (fun b => entries b.code)

theorem accepted {e : Entry} (mem : e∈catalog) : e.check=true := by
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp mem
  exact entry_ok b.accept hb

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    ∀e∈catalog, ∀m∈e.caps, ¬∀f∈e.chart m,f∈allFaces D A hb cut full := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  exact fun e he m hm shaped => excludes e (accepted he) hm T shaped cap

theorem without_caps {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (none : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) :
    ∀e∈catalog, 0∈e.caps → e.word=word D A hb cut → e.central≠centralCode D A hb cut :=
  fun e h m w c => uncapped D A hb full none cut small cap e (accepted h) m w c

end DiskCovering.N26.Residual.B16NinePrices
