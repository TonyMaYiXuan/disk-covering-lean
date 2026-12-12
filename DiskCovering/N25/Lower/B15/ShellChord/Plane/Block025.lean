module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem row389 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (21/10)*(P.Y 1) + (11/10)*(P.Y 7) + (17/20)*(P.arc 1) + (17/20)*(P.arc 7) ≤ (209363/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 4 0 ear0 true true
  push_cast at h
  linarith only [h]

theorem row390 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (3/2)*(P.Y 1) + (1/2)*(P.Y 7) + (5/4)*(P.arc 1) + (5/4)*(P.arc 7) ≤ (202081/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 5 0 ear0 true true
  push_cast at h
  linarith only [h]

theorem row391 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (9/5)*(P.Y 1) + (4/5)*(P.Y 7) + (5/4)*(P.arc 1) + (5/4)*(P.arc 7) ≤ (429767/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 6 0 ear0 true true
  push_cast at h
  linarith only [h]

theorem row393 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (3/2)*(P.X 2) + (3/2)*(P.Y 7) + (1/2)*(P.arc 2) + (1/2)*(P.arc 7) ≤ (443269/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 1 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row394 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + 2*(P.X 2) + 2*(P.Y 7) + (1/2)*(P.arc 2) + (1/2)*(P.arc 7) ≤ (511531/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 2 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row396 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (11/10)*(P.X 2) + (11/10)*(P.Y 7) + (17/20)*(P.arc 2) + (17/20)*(P.arc 7) ≤ (209363/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 4 0 ear0 true false
  push_cast at h
  linarith only [h]

theorem row404 : (3/2)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (3/2)*(P.Y 1) + (5/4)*(P.arc 0) + (5/4)*(P.arc 1) ≤ (202081/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 5 0 ear0 false true
  push_cast at h
  linarith only [h]

theorem row407 : (5/2)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (3/2)*(P.X 2) + (1/2)*(P.arc 0) + (1/2)*(P.arc 2) ≤ (443269/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 1 0 ear0 false false
  push_cast at h
  linarith only [h]

theorem row410 : (21/10)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (11/10)*(P.X 2) + (17/20)*(P.arc 0) + (17/20)*(P.arc 2) ≤ (209363/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 4 0 ear0 false false
  push_cast at h
  linarith only [h]

theorem row411 : (3/2)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (1/2)*(P.X 2) + (5/4)*(P.arc 0) + (5/4)*(P.arc 2) ≤ (202081/500000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 5 0 ear0 false false
  push_cast at h
  linarith only [h]

theorem row412 : (9/5)*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + (4/5)*(P.X 2) + (5/4)*(P.arc 0) + (5/4)*(P.arc 2) ≤ (429767/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 6 0 ear0 false false
  push_cast at h
  linarith only [h]

omit domain in
theorem row414 (_domain : P.Profile [0] none) : -1*(P.X 0) + -1*(P.Y 0) + -1*(P.X 1) + -1*(P.Y 1) + -1*(P.X 2) + -1*(P.Y 2) + -1*(P.X 3) + -1*(P.Y 3) + -1*(P.X 4) + -1*(P.Y 4) + -1*(P.X 5) + -1*(P.Y 5) + -1*(P.X 6) + -1*(P.Y 6) + -1*(P.X 7) + -1*(P.Y 7) ≤ -1 := by
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025
