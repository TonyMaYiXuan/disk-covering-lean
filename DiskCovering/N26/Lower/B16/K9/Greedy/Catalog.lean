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

namespace DiskCovering.N26.Residual.B16NineGreedy
open Classification Classification.ActualCentral B16Ring Candidate CentralRootBlock TwoLayerBoundaryCount

structure Block where
  code : CompactData.Payload
  accept : checked code=true

def blocks : List Block := [
  ⟨Block000.code,Block000.accepted⟩,
  ⟨Block001.code,Block001.accepted⟩,
  ⟨Block002.code,Block002.accepted⟩,
  ⟨Block003.code,Block003.accepted⟩,
  ⟨Block004.code,Block004.accepted⟩,
  ⟨Block005.code,Block005.accepted⟩,
  ⟨Block006.code,Block006.accepted⟩,
  ⟨Block007.code,Block007.accepted⟩,
  ⟨Block008.code,Block008.accepted⟩,
  ⟨Block009.code,Block009.accepted⟩,
  ⟨Block010.code,Block010.accepted⟩]

def catalog := blocks.flatMap (fun b => entries b.code)

theorem accepted {e : Entry} (h : e∈catalog) : e.checked=true := by
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp h
  exact read_ok b.accept mem

theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    ∀e∈catalog,e.price.fits (allFaces D A hb cut full)≠true := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  exact fun e mem hit => B16CorePaths.sound T e.price (Bool.and_eq_true_iff.mp (accepted mem)).1 hit cap

theorem without_caps {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (none : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) :
    ∀e∈catalog, e.word=word D A hb cut → e.supports (centralCode D A hb cut)≠true :=
  fun e h w => uncapped D A hb cut small full none cap e (accepted h) w

end DiskCovering.N26.Residual.B16NineGreedy
