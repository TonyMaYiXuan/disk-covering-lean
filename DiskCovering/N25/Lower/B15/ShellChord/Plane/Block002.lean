module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002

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
theorem row153 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 4) + (1/2)*(P.arc 4) ≤ (96421/1000000) := by
  have h : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row155 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 4) + (3/4)*(P.arc 4) ≤ (7123/62500) := by
  have h : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row165 (_domain : P.Profile [0] (some 0)) : 1*(P.X 5) + (21/100)*(P.arc 5) ≤ (80157/1000000) := by
  have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row167 (_domain : P.Profile [0] (some 0)) : 1*(P.X 5) + (13/40)*(P.arc 5) ≤ (171299/2000000) := by
  have h : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row169 (_domain : P.Profile [0] (some 0)) : 1*(P.X 5) + (1/2)*(P.arc 5) ≤ (96421/1000000) := by
  have h : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row171 (_domain : P.Profile [0] (some 0)) : 1*(P.X 5) + (3/4)*(P.arc 5) ≤ (7123/62500) := by
  have h : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row181 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 5) + (21/100)*(P.arc 5) ≤ (80157/1000000) := by
  have h : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row183 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 5) + (13/40)*(P.arc 5) ≤ (171299/2000000) := by
  have h : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row185 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 5) + (1/2)*(P.arc 5) ≤ (96421/1000000) := by
  have h : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row187 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 5) + (3/4)*(P.arc 5) ≤ (7123/62500) := by
  have h : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row197 (_domain : P.Profile [0] (some 0)) : 1*(P.X 6) + (21/100)*(P.arc 6) ≤ (80157/1000000) := by
  have h : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row199 (_domain : P.Profile [0] (some 0)) : 1*(P.X 6) + (13/40)*(P.arc 6) ≤ (171299/2000000) := by
  have h : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row201 (_domain : P.Profile [0] (some 0)) : 1*(P.X 6) + (1/2)*(P.arc 6) ≤ (96421/1000000) := by
  have h : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row203 (_domain : P.Profile [0] (some 0)) : 1*(P.X 6) + (3/4)*(P.arc 6) ≤ (7123/62500) := by
  have h : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row213 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 6) + (21/100)*(P.arc 6) ≤ (80157/1000000) := by
  have h : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row215 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 6) + (13/40)*(P.arc 6) ≤ (171299/2000000) := by
  have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row217 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 6) + (1/2)*(P.arc 6) ≤ (96421/1000000) := by
  have h : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
