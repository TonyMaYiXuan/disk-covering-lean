module

public import DiskCovering.N28.Lower.B17.K9.Unmarked.Results

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineNoEar
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier
open DiskCovering.N28.Lower.Energy.Area.BandWords
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped Classical
noncomputable section

/-- Every labelled triangulation of the original saturated nine-shell disk
is inspected in the reading of its authentic annular word. The two measured
deep stars, the shared Voronoi faces and the ordered switch points are
realized by that same disk. -/
theorem excluded {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (hb : C.count=17) (hk : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (span : ∀ i,A.advance i≤3) : False := by
  obtain ⟨⟨rev,S,hm,_,_⟩,_,stars,_⟩:=DiskCovering.N28.Lower.B17.ActualRoutes.nine A hb hk Q ho hn hu hp span
  obtain ⟨X⟩:=DiskCovering.N28.Lower.B17.K9.NineBodies.chart S hb hk Q hu hn hp stars
  obtain ⟨plan,id,ok⟩:=Unmarked.NineUnmarked.selected hm
  exact DiskCovering.N28.Lower.B17.K9.NineUnmarked.run X plan ok id hb hk Q ho hu hn

end
end DiskCovering.N28.Lower.B17.K9.NineNoEar
