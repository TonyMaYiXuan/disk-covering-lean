module

public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Blocks.Block001

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring TrialWindows.Residual.B16TrialWindows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Exact.Certificate.CompactStream

def blocks : List (Subtype (fun p : Payload => TrialWindows.Residual.B16TrialWindows.checked p=true)) := [
  ⟨Blocks.Residual.B16NineWindowTrials.Block000.data,Blocks.Residual.B16NineWindowTrials.Block000.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block001.data,Blocks.Residual.B16NineWindowTrials.Block001.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block002.data,Blocks.Residual.B16NineWindowTrials.Block002.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block003.data,Blocks.Residual.B16NineWindowTrials.Block003.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block004.data,Blocks.Residual.B16NineWindowTrials.Block004.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block005.data,Blocks.Residual.B16NineWindowTrials.Block005.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block006.data,Blocks.Residual.B16NineWindowTrials.Block006.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block007.data,Blocks.Residual.B16NineWindowTrials.Block007.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block008.data,Blocks.Residual.B16NineWindowTrials.Block008.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block009.data,Blocks.Residual.B16NineWindowTrials.Block009.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block010.data,Blocks.Residual.B16NineWindowTrials.Block010.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block011.data,Blocks.Residual.B16NineWindowTrials.Block011.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block012.data,Blocks.Residual.B16NineWindowTrials.Block012.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block013.data,Blocks.Residual.B16NineWindowTrials.Block013.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block014.data,Blocks.Residual.B16NineWindowTrials.Block014.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block015.data,Blocks.Residual.B16NineWindowTrials.Block015.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block016.data,Blocks.Residual.B16NineWindowTrials.Block016.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block017.data,Blocks.Residual.B16NineWindowTrials.Block017.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block018.data,Blocks.Residual.B16NineWindowTrials.Block018.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block019.data,Blocks.Residual.B16NineWindowTrials.Block019.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block020.data,Blocks.Residual.B16NineWindowTrials.Block020.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block021.data,Blocks.Residual.B16NineWindowTrials.Block021.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block022.data,Blocks.Residual.B16NineWindowTrials.Block022.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block023.data,Blocks.Residual.B16NineWindowTrials.Block023.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block024.data,Blocks.Residual.B16NineWindowTrials.Block024.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block025.data,Blocks.Residual.B16NineWindowTrials.Block025.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block026.data,Blocks.Residual.B16NineWindowTrials.Block026.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block027.data,Blocks.Residual.B16NineWindowTrials.Block027.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block028.data,Blocks.Residual.B16NineWindowTrials.Block028.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block029.data,Blocks.Residual.B16NineWindowTrials.Block029.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block030.data,Blocks.Residual.B16NineWindowTrials.Block030.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block031.data,Blocks.Residual.B16NineWindowTrials.Block031.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block032.data,Blocks.Residual.B16NineWindowTrials.Block032.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block033.data,Blocks.Residual.B16NineWindowTrials.Block033.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block034.data,Blocks.Residual.B16NineWindowTrials.Block034.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block035.data,Blocks.Residual.B16NineWindowTrials.Block035.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block036.data,Blocks.Residual.B16NineWindowTrials.Block036.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block037.data,Blocks.Residual.B16NineWindowTrials.Block037.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block038.data,Blocks.Residual.B16NineWindowTrials.Block038.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block039.data,Blocks.Residual.B16NineWindowTrials.Block039.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block040.data,Blocks.Residual.B16NineWindowTrials.Block040.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block041.data,Blocks.Residual.B16NineWindowTrials.Block041.passed⟩,
  ⟨Blocks.Residual.B16NineWindowTrials.Block042.data,Blocks.Residual.B16NineWindowTrials.Block042.passed⟩]
def catalog := blocks.flatMap fun b => systems b.val

theorem original_rows {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    ∀p∈catalog, p.fits (word D A hb cut) (Caps.Residual.B16Caps.Fans.network
      (Caps.Residual.B16Caps.Fans.fan D hb A full cut) (centralCode D A hb cut))≠true := by
  intro p listed
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp listed
  exact original D A hm hb cut s9 full single cap p (fromChecked b.property mem)

end DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
