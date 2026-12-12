module

public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.LocalPort

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

/-- Every ordinary ten-shell, two-deep low-degree patch is excluded. The
canonical reading and all triangle incidences are supplied by the input
Voronoi diagram. -/
theorem excludes (A : Frame d σ C) (h16 : C.count=16) (h10 : A.rim.size=10)
    (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hw : ∀ i,A.advance i≤3)
    (_hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) : False := by
  obtain ⟨rev,S,word,_⟩:=DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.original A h16 h10 (by decide) Q ho hw hn hu hp hx hd
  obtain ⟨s,hm,eq⟩:=TenBlocks.at_word word
  obtain ⟨l,inBank,inList⟩:=List.mem_flatten.mp hm
  exact Router.excludes s (List.all_eq_true.mp (TenBlocks.accepted inBank) s inList) S eq
    h16 h10 Q ho hn hu hp hx hd

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch
