module

public import DiskCovering.N28.Lower.Classification.SegmentTransport
public import DiskCovering.N28.Lower.Candidate.Variance
public import DiskCovering.N28.Lower.Candidate.Bernstein.ModeBounds

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.CaseCover
open Root (upperRadius)
open Geometry.Basic (length)

open DiskCovering.N28.Lower.Candidate Candidate.Fourier DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Harmonic.HarmonicFourier
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators

private theorem Segment.price {d : Fin 28 → Point} {σ : ℝ} {Z : Realization d σ}
    (G : Segment Z) : G.Price := by
  change (∑ i, G.shift i^2) / 400000 ≤ Candidate.Variance.truePotential Z.θ
  rw [G.endpoint]
  refine Candidate.Variance.segment_price_of_centers Candidate.CenterEquilibrium.balanced
    G.start G.shift G.root_anchors ?_
  intro t ht
  change ∃ x : Fin 16 → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    Candidate.Bernstein.wholeValue x G.shift ≤
      second rawFrequencyReal dyadicCoefficients (line G.start (Fin.cases 0 G.shift) t)
        (Fin.cases 0 G.shift)
  rw [G.line_eq]
  have h := Candidate.GapChart.segment_gaps (Candidate.AnchorChart.gap Candidate.AnchorChart.rootAnchor) G.gaps t ht
    (fun i => (Candidate.AnchorChart.root_gaps.1 i).2) G.gap_cap Candidate.AnchorChart.root_gaps.2 G.gap_sum
  exact Candidate.Bernstein.ModeBounds.ordered _ _ G.shift h.1 h.2

/-- A cover realizing the original candidate contacts has the candidate
radius as a lower bound and lies strictly inside the radial transport cap. -/
theorem OriginalFaces.competitor_bounds {d : Fin 28 → Point} {C : BoundaryCycle d}
    (F : OriginalFaces C) (hn : NormalizedCover d upperRadius) {σ : ℝ}
    (hc : covers 28 d σ) (hu : σ < upperRadius) :
    radius ≤ σ ∧ ∀ i, length (d i) < 24/25 :=
  F.competitor_bounds_of_price hn hc hu (F.rootSegment hn hc hu).price

end DiskCovering.N28.Lower.Classification.CaseCover
