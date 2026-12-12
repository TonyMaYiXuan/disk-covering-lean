module

public import DiskCovering.N23.Lower.Residual.B14AdjacentThree
public import DiskCovering.N23.Lower.Residual.B14EarCluster

@[expose] public section

/-! Complete actual-cover exclusion of the B14 seven-shallow/two-deep
branch. The old ambiguous DBM rows remain rejected: their residual words
are instead excluded by one continuous radial seven-owner cluster bound. -/
namespace DiskCovering.N23.Lower.Residual

open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Residual.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Classification.StrictVoronoiCover
noncomputable section

theorem b14_double_deep_excludes (D : StrictVoronoiCover) (hB : D.B=14)
    (hs : D.centralShell.card=7) (hz : D.centralDeep.card=2)
    (hq : D.outsideCentral.card=0) : False := by
  have hsize : D.centralBoundary.size=7:=D.centralBoundary_size.trans hs
  by_cases hc : D.capCount=0
  · let P : B14ActualAnnulus.Data D:=⟨hB,hsize,hq,hc⟩
    exact P.excludes hz
  · obtain ⟨ear⟩:=D.b14_ear_exists hB (Nat.pos_of_ne_zero hc)
    let P : B14ActualEar.Data D:=⟨ear,hsize,hq⟩
    exact B14EarCluster.Data.excludes P

end
end DiskCovering.N23.Lower.Residual
