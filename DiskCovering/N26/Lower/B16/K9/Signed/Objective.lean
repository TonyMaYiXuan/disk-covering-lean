module

public import DiskCovering.N26.Lower.B16.Bare.Signed
public import DiskCovering.N26.Lower.B16.Caps.Realization
public import DiskCovering.N26.Lower.B16.FanPrices.BoundaryFloor

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Uniform.Residual.B16Uniform
open scoped BigOperators

theorem lower_tight {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Ring.Residual.B16Ring.Metric.Faces}
    (T : RealizationOf D fs) (cap : R≤workingUpper) :
    (3378128603:ℝ)/10^9 ≤ (∑ i, cross (q T i) (q T (finRotate 16 i)) / 2) +
      (13/25)*(∑ i, sqDist (q T i) (q T (finRotate 16 i)) / 4) := by
  rw [anchor_sum T (fun a b => cross a b / 2),anchor_sum T (fun a b => sqDist a b / 4)]
  have hb : D.B=16 := by simpa using (Fintype.card_congr T.arc).symm
  have h := FanPrices.Residual.B16FanPrices.priced_lower (D:=D) cap hb (13/25) (by norm_num)
  linarith only [h]

end DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
