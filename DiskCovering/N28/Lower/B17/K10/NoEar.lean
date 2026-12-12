module

public import DiskCovering.N28.Lower.B17.K10.Coverage.Results
public import DiskCovering.N28.Lower.B17.ActualRoutes

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenNoEar
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.Energy.Area.BandWords
open scoped Classical
noncomputable section

/-- The complete ten-shell original rim of a seventeen-owner competitor
cannot have zero exterior owner faces. A single shared-price assignment
realizes every prescribed disk witness and every signed face payment. -/
theorem excluded {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (hb : C.count=17) (hk : A.rim.size=10) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (span : ∀ i,A.advance i≤3) : False := by
  obtain ⟨full,counts⟩|⟨_,_,_,counts⟩ := DiskCovering.N28.Lower.B17.ActualRoutes.block_types A hb
  · have hz : A.root.val∈deepSites d := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    have one : (deepSites d).card=1 := by rcases counts with a|a|a <;> omega
    have D : deepSites d={A.root.val} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz,fun v hv =>
      Finset.card_le_one_iff.mp (by omega : (deepSites d).card≤1) hv hz⟩
    obtain ⟨⟨rev,S,hword,_,_,_⟩,star,_⟩ := DiskCovering.N28.Lower.B17.ActualRoutes.ten A hb hk ho hn hu hp span
    obtain ⟨lo,hi,_⟩ := star _ hz
    exact DiskCovering.N28.Lower.B17.K10.TenCoverage.excludes A S D hb hk ho hu hn hp span _ rfl hword (Coverage.TenCoverage.Results.paid hword) ⟨lo,hi⟩
  · rcases counts with a|a <;> omega

end
end DiskCovering.N28.Lower.B17.K10.TenNoEar
