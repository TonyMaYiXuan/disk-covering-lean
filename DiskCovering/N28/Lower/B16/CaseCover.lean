module

public import DiskCovering.N28.Lower.B16.CandidateCase
public import DiskCovering.N28.Lower.B16.FlatEars.Original
public import DiskCovering.N28.Lower.B16.K10.Core.Chart
public import DiskCovering.N28.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N28.Lower.B16
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open DiskCovering.N28.Lower.Classification DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.B16.CentralRuns

/-- The two saturated high-degree layers give the original candidate's radius
and radial margin, or contradict the checked prices. -/
theorem bounds_of_low
    (low : ∀ {d : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor d r),
      PrivateWitnesses d r → A.diagram.cycle.count=16 →
      (∃ z ∉ unitBoundaryCells d, (neighbors d z).card<6) → False) :
    DiskCovering.N28.Lower.Classification.CaseCover.SixteenOwners := by
  intro d r A hp h16
  by_cases hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card
  · obtain ⟨F⟩ := A.central le_rfl hp
    obtain ⟨hQ,⟨h9,h3⟩|⟨h10,h2⟩⟩ := FlatLayers.routes F h16 hd
    · let H := K9.DeepCount.shape_of_degree F hp hd
      obtain ⟨R⟩ := exists_run F H h9 h3
      rcases R.alternatives H h16 hQ hd h9 h3 with ⟨hone,_⟩ | ⟨ho,_,_⟩
      · exact (FlatEars.excludes_original A F hp h16 hQ h9 h3 hone hd).elim
      · exact CentralCandidate.no_ear_nine_bounds A hp h16 hQ h9 h3 ho hd
    · exact (K10.Core.TenCore.excludes_ten A F hp h16 hQ h10 h2 (FlatLayers.six F h16 hQ h10 hd)).elim
  · push Not at hd
    exact (low A hp h16 hd).elim

end DiskCovering.N28.Lower.B16
