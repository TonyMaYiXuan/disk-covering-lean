module

public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block003
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block004
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block005
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block006
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block007
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block008
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block009
public import DiskCovering.N26.Lower.B16.K9.Greedy.Blocks.Block010

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Greedy.Residual.B16NineGreedy
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Block where
  code : Exact.Certificate.CompactStream.Payload
  accept : checked code=true

def blocks : List Block := [
  ⟨Blocks.Residual.B16NineGreedy.Block000.code,Blocks.Residual.B16NineGreedy.Block000.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block001.code,Blocks.Residual.B16NineGreedy.Block001.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block002.code,Blocks.Residual.B16NineGreedy.Block002.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block003.code,Blocks.Residual.B16NineGreedy.Block003.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block004.code,Blocks.Residual.B16NineGreedy.Block004.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block005.code,Blocks.Residual.B16NineGreedy.Block005.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block006.code,Blocks.Residual.B16NineGreedy.Block006.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block007.code,Blocks.Residual.B16NineGreedy.Block007.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block008.code,Blocks.Residual.B16NineGreedy.Block008.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block009.code,Blocks.Residual.B16NineGreedy.Block009.accepted⟩,
  ⟨Blocks.Residual.B16NineGreedy.Block010.code,Blocks.Residual.B16NineGreedy.Block010.accepted⟩]

def catalog := blocks.flatMap (fun b => entries b.code)

theorem accepted {e : Entry} (h : e∈catalog) : e.checked=true := by
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp h
  exact read_ok b.accept mem

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    ∀e∈catalog,e.price.fits (allFaces D A hb cut full)≠true := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  exact fun e mem hit => CorePaths.Residual.B16CorePaths.sound T e.price (Bool.and_eq_true_iff.mp (accepted mem)).1 hit cap

theorem without_caps {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (none : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) :
    ∀e∈catalog, e.word=word D A hb cut → e.supports (centralCode D A hb cut)≠true :=
  fun e h w => uncapped D A hb cut small full none cap e (accepted h) w

end DiskCovering.N26.Lower.B16.K9.Greedy.Residual.B16NineGreedy
