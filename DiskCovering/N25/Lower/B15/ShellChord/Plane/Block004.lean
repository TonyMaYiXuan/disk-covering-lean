module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem row423 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (9/5)*(P.Y 1) + (4/5)*(P.Y 7) + (5/4)*(P.arc 1) + (5/4)*(P.arc 7) ≤ (429767/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 6 0 ear0 true true
  push_cast at h
  linarith only [h]

theorem row425 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (3/2)*(P.X 2) + (3/2)*(P.Y 7) + (1/2)*(P.arc 2) + (1/2)*(P.arc 7) ≤ (443269/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 1 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row426 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + 2*(P.X 2) + 2*(P.Y 7) + (1/2)*(P.arc 2) + (1/2)*(P.arc 7) ≤ (511531/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 2 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row427 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (4/5)*(P.X 2) + (4/5)*(P.Y 7) + (17/20)*(P.arc 2) + (17/20)*(P.arc 7) ≤ (193643/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 3 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row428 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (11/10)*(P.X 2) + (11/10)*(P.Y 7) + (17/20)*(P.arc 2) + (17/20)*(P.arc 7) ≤ (209363/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 4 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row434 : (9/5)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (9/5)*(P.Y 1) + (17/20)*(P.arc 1) + (17/20)*(P.arc 7) ≤ (193643/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 3 0 ear0 false true
  have sameArc_fix : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  rw [sameArc_fix] at h
  push_cast at h
  linarith only [h]

theorem row437 : (9/5)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (9/5)*(P.Y 1) + (5/4)*(P.arc 1) + (5/4)*(P.arc 7) ≤ (429767/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 6 0 ear0 false true
  have sameArc_fix : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  rw [sameArc_fix] at h
  push_cast at h
  linarith only [h]

theorem row441 : (9/5)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (4/5)*(P.X 2) + (17/20)*(P.arc 2) + (17/20)*(P.arc 7) ≤ (193643/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 3 0 ear0 false false
  have sameArc_fix : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  rw [sameArc_fix] at h
  push_cast at h
  linarith only [h]

omit domain in
theorem row446 (_domain : P.Profile [0] (some 0)) : -1*(P.X 0) + -1*(P.Y 0) + -1*(P.X 1) + -1*(P.Y 1) + -1*(P.X 2) + -1*(P.Y 2) + -1*(P.X 3) + -1*(P.Y 3) + -1*(P.X 4) + -1*(P.Y 4) + -1*(P.X 5) + -1*(P.Y 5) + -1*(P.X 6) + -1*(P.Y 6) + -1*(P.X 7) + -1*(P.Y 7) ≤ -1 := by
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004
