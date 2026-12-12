module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001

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

omit domain in
theorem row87 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 2) + (13/40)*(P.arc 2) ≤ (171299/2000000) := by
  have h : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row89 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 2) + (1/2)*(P.arc 2) ≤ (96421/1000000) := by
  have h : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row91 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 2) + (3/4)*(P.arc 2) ≤ (7123/62500) := by
  have h : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row101 (_domain : P.Profile [0] (some 0)) : 1*(P.X 3) + (21/100)*(P.arc 3) ≤ (80157/1000000) := by
  have h : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row103 (_domain : P.Profile [0] (some 0)) : 1*(P.X 3) + (13/40)*(P.arc 3) ≤ (171299/2000000) := by
  have h : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row105 (_domain : P.Profile [0] (some 0)) : 1*(P.X 3) + (1/2)*(P.arc 3) ≤ (96421/1000000) := by
  have h : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row107 (_domain : P.Profile [0] (some 0)) : 1*(P.X 3) + (3/4)*(P.arc 3) ≤ (7123/62500) := by
  have h : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row117 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 3) + (21/100)*(P.arc 3) ≤ (80157/1000000) := by
  have h : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row119 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 3) + (13/40)*(P.arc 3) ≤ (171299/2000000) := by
  have h : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row121 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 3) + (1/2)*(P.arc 3) ≤ (96421/1000000) := by
  have h : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row123 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 3) + (3/4)*(P.arc 3) ≤ (7123/62500) := by
  have h : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row133 (_domain : P.Profile [0] (some 0)) : 1*(P.X 4) + (21/100)*(P.arc 4) ≤ (80157/1000000) := by
  have h : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row135 (_domain : P.Profile [0] (some 0)) : 1*(P.X 4) + (13/40)*(P.arc 4) ≤ (171299/2000000) := by
  have h : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row137 (_domain : P.Profile [0] (some 0)) : 1*(P.X 4) + (1/2)*(P.arc 4) ≤ (96421/1000000) := by
  have h : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row139 (_domain : P.Profile [0] (some 0)) : 1*(P.X 4) + (3/4)*(P.arc 4) ≤ (7123/62500) := by
  have h : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row149 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 4) + (21/100)*(P.arc 4) ≤ (80157/1000000) := by
  have h : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row151 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 4) + (13/40)*(P.arc 4) ≤ (171299/2000000) := by
  have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
