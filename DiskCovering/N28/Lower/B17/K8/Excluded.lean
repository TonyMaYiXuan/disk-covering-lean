module

public import DiskCovering.N28.Lower.B17.K8.LocalChecks
public import DiskCovering.N28.Lower.B17.Sectors.Saturated

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightLocal
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock DiskCovering.N28.Lower.Energy.Area.Network
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

/-- Exclusion of the original saturated 17-owner, eight-shell, three-deep
annulus without an outer ear. All fans, interior witnesses, and both
polygons are taken from this one normalized cover. -/
theorem original (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) : False :=by
  obtain ⟨rev,S,dss,a,ha,g,⟨L⟩⟩:=chart A h17 h8 Q ho hu hn hp
  obtain ⟨O,F⟩:=actual_faces A S h17 (by decide) Q ho
  obtain ⟨b,hb,r,hr,id,forbid⟩:=DiskCovering.N28.Lower.B17.OneTriple.at_key _ (catalog dss a ha)
  have shape:=readBlock b.2 ((List.forall_iff_forall_mem.mp checked) _ hb) r hr dss a id
  exact forbid (assignment O L) (fun q hq=>paid O L h17 h8 Q hu hn hp F (funext g) q (List.all_eq_true.mp shape q hq))

/-- This version requires only the owner and shell counts of the strict cover.
Saturation of its central block follows from the eight genuine SSO areas. -/
theorem no_unmarked (h17 : C.count=17) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) : False :=
  original A h17 h8 (DiskCovering.N28.Lower.B17.Sectors.saturated (A:=A) h17 hn hp) ho hu hn hp

end
end DiskCovering.N28.Lower.B17.K8.EightLocal
