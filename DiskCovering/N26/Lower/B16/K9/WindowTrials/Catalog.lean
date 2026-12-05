module

public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Blocks.Block001

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineWindowTrials
open Classification Classification.ActualCentral B16Ring B16TrialWindows
open CentralRootBlock TwoLayerBoundaryCount CompactData

def blocks : List (Subtype (fun p : Payload => B16TrialWindows.checked p=true)) := [
  ⟨Block000.data,Block000.passed⟩,
  ⟨Block001.data,Block001.passed⟩,
  ⟨Block002.data,Block002.passed⟩,
  ⟨Block003.data,Block003.passed⟩,
  ⟨Block004.data,Block004.passed⟩,
  ⟨Block005.data,Block005.passed⟩,
  ⟨Block006.data,Block006.passed⟩,
  ⟨Block007.data,Block007.passed⟩,
  ⟨Block008.data,Block008.passed⟩,
  ⟨Block009.data,Block009.passed⟩,
  ⟨Block010.data,Block010.passed⟩,
  ⟨Block011.data,Block011.passed⟩,
  ⟨Block012.data,Block012.passed⟩,
  ⟨Block013.data,Block013.passed⟩,
  ⟨Block014.data,Block014.passed⟩,
  ⟨Block015.data,Block015.passed⟩,
  ⟨Block016.data,Block016.passed⟩,
  ⟨Block017.data,Block017.passed⟩,
  ⟨Block018.data,Block018.passed⟩,
  ⟨Block019.data,Block019.passed⟩,
  ⟨Block020.data,Block020.passed⟩,
  ⟨Block021.data,Block021.passed⟩,
  ⟨Block022.data,Block022.passed⟩,
  ⟨Block023.data,Block023.passed⟩,
  ⟨Block024.data,Block024.passed⟩,
  ⟨Block025.data,Block025.passed⟩,
  ⟨Block026.data,Block026.passed⟩,
  ⟨Block027.data,Block027.passed⟩,
  ⟨Block028.data,Block028.passed⟩,
  ⟨Block029.data,Block029.passed⟩,
  ⟨Block030.data,Block030.passed⟩,
  ⟨Block031.data,Block031.passed⟩,
  ⟨Block032.data,Block032.passed⟩,
  ⟨Block033.data,Block033.passed⟩,
  ⟨Block034.data,Block034.passed⟩,
  ⟨Block035.data,Block035.passed⟩,
  ⟨Block036.data,Block036.passed⟩,
  ⟨Block037.data,Block037.passed⟩,
  ⟨Block038.data,Block038.passed⟩,
  ⟨Block039.data,Block039.passed⟩,
  ⟨Block040.data,Block040.passed⟩,
  ⟨Block041.data,Block041.passed⟩,
  ⟨Block042.data,Block042.passed⟩]
def catalog := blocks.flatMap fun b => systems b.val

theorem original_rows {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center)
    (single : CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    ∀p∈catalog, p.fits (word D A hb cut) (B16Caps.Fans.network
      (B16Caps.Fans.fan D hb A full cut) (centralCode D A hb cut))≠true := by
  intro p listed
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp listed
  exact original D A hm hb cut s9 full single cap p (fromChecked b.property mem)

end DiskCovering.N26.Residual.B16NineWindowTrials
