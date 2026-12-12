module

public import DiskCovering.N26.Lower.B15.K10.Core.Blocks.Block002
public import DiskCovering.N26.Lower.B15.K10.Core.ExtraMarks

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
open DiskCovering.N26.Lower.Exact (workingUpper)
open Blocks.Residual.B15TenCore.Projection (block002 checked002)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Residual.FanTopology

def blocks : List {p : Exact.Certificate.CompactStream.Payload // checked p=true} := [⟨block002,checked002⟩]

def projected : List Faces := blocks.flatMap fun p => (systems p.val).map System.faces

def faces : List Faces := projected ++ DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.ExtraMarks.shapes

theorem absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hb : D.B=15)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (hm : D.m=26) (hk : A.rim.size≤10) (hR : R≤workingUpper)
    (p : Minimality.PhysicalChart.Placement) (flip : Bool) (q : Faces) (listed : q∈faces)
    (test : Minimality.SignedFan.fits (Minimality.SignedFan.realFan D A hb full) (Minimality.SignedFan.realMask D A hb) p flip q=true) : False := by
  rcases List.mem_append.mp listed with spatial|unsigned
  swap
  · exact DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.ExtraMarks.absent D A hb full hm hk hR p flip unsigned test
  obtain ⟨block,_,hit⟩ := List.mem_flatMap.mp spatial
  obtain ⟨s,mem,e⟩ := List.mem_map.mp hit
  rw [←e] at test
  exact system_excludes s (Minimality.SignedFan.chart D A hb full hm hk hR p flip s.faces test) hR
    (checked_system block.property mem)

end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
