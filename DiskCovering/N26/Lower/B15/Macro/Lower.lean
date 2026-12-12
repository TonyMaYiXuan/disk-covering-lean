module

public import DiskCovering.N26.Lower.B15.Physical.BoundaryFloor

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)

theorem lower (b : Bool) (cap : R ≤ workingUpper) :
    (floorPrice b : ℝ) ≤ (∑ i, cross (pinPoint T i) (pinPoint T (finRotate 15 i)) / 2) +
      (chord b : ℝ)*(∑ i, sqDist (pinPoint T i) (pinPoint T (finRotate 15 i)) / 4) := by
  rw [pin_sum T (fun a b => cross a b / 2),pin_sum T (fun a b => sqDist a b / 4)]
  cases b
  · simpa [floorPrice,chord] using DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.unpriced_lower (D := D) cap
  · have hb : D.B=15 := by simpa using (Fintype.card_congr T.arc).symm
    have bound := DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.priced_lower (D := D) cap hb (11/20) (by norm_num)
    have floor : (floorPrice true : ℝ) ≤
        (15/2)*((406736643075:ℝ)/10^12+(11/20)*(1-913545457643/10^12)) := by norm_num [floorPrice]
    simpa [chord] using floor.trans bound

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
