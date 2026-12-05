module

public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block002
public import DiskCovering.N26.Lower.B15.K10.Core.ExtraMarks

@[expose] public section

namespace DiskCovering.N26.Residual.B15TenCore.Projection
open UnitDiskVoronoi Classification Minimality FanTopology

def blocks : List {p : CompactData.Payload // checked p=true} := [⟨block002,checked002⟩]

def projected : List Faces := blocks.flatMap fun p => (systems p.val).map System.faces

def faces : List Faces := projected ++ ExtraMarks.shapes

theorem absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : ActualCentral.Frame D.center D.rho D.boundary) (hb : D.B=15)
    (full : CentralRootBlock.originalBlock A.root=TwoLayerBoundaryCount.interiorSites D.center)
    (hm : D.m=26) (hk : A.rim.size≤10) (hR : R≤workingUpper)
    (p : PhysicalChart.Placement) (flip : Bool) (q : Faces) (listed : q∈faces)
    (test : SignedFan.fits (SignedFan.realFan D A hb full) (SignedFan.realMask D A hb) p flip q=true) : False := by
  rcases List.mem_append.mp listed with spatial|unsigned
  swap
  · exact ExtraMarks.absent D A hb full hm hk hR p flip unsigned test
  obtain ⟨block,_,hit⟩ := List.mem_flatMap.mp spatial
  obtain ⟨s,mem,e⟩ := List.mem_map.mp hit
  rw [←e] at test
  exact system_excludes s (SignedFan.chart D A hb full hm hk hR p flip s.faces test) hR
    (checked_system block.property mem)

end DiskCovering.N26.Residual.B15TenCore.Projection
