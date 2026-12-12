module

public import DiskCovering.N24.Lower.B13.FaceTransport
public import DiskCovering.N24.Lower.B13.DualLedger
public import DiskCovering.N24.Lower.Classification.GlobalLower
public import DiskCovering.N24.Configuration

@[expose] public section

namespace DiskCovering.N24.Lower.B13
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

/-- The same 33 true faces and eleven true nonowner stars pay the strict
dual upper bound and the strict outward owner-area lower bound. -/
theorem impossible {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hu : R≤comparisonRadius)
    (hb : D.B=13) (hm : D.m=24) : False := by
  obtain ⟨C⟩:=Central.patch D hu hb hm
  obtain ⟨L⟩:=CoreLabels.labels D C hu hb hm
  obtain ⟨j,t,e,tags⟩:=FaceTransport.aligned D C L hu hb hm
  let inner : Fin 11 ↪ Fin D.m :=
    ⟨fun v=>L.site (CoreDirectory.act t v),L.site.injective.comp (DecorationChecks.act_injective t)⟩
  have interior v : inner v∉unitBoundaryCells D.center :=
    mem_interiorSites.mp (originalBlock_subset C.root (CoreBounds.site_mem D C L _))
  let X:=DualLedger.of_tags D j e inner interior tags
  have hr:=Degree.positive_radius D
  have upper:=DualLedger.model_bound D j X hr
  have lower:=Minimality.B13OwnerArea.sharp_area_actual D hu hb
  rw [←Finset.sum_div] at upper
  exact (lt_asymm ((div_lt_iff₀ (sq_pos_of_pos hr)).mp upper) lower)

theorem excluded {R : ℝ} (hu : R≤comparisonRadius) : DiskCovering.N24.Lower.Classification.Excluded R .b13 := by
  intro ρ D _ real
  exact impossible D hu real.2.1 real.2.2.1

theorem excluded_radius : DiskCovering.N24.Lower.Classification.Excluded radius .b13 := by
  apply excluded
  simpa only [comparisonRadius,comparisonQ,Rat.cast_div,Rat.cast_ofNat] using Root.radius_lt_upper.le

end
end DiskCovering.N24.Lower.B13
