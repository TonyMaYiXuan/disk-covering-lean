module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021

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

theorem row0 : -1*(P.arc 0) + -1*(P.arc 1) + -1*(P.arc 2) + -1*(P.arc 3) + -1*(P.arc 4) + -1*(P.arc 5) + -1*(P.arc 6) + -1*(P.arc 7) ≤ (-1154817/2500000) := by
  have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [P.boundary_count] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  linarith only [h]

omit domain in
theorem row11 (_domain : P.Profile [0] none) : 1*(P.X 0) + (3/4)*(P.arc 0) ≤ (7123/62500) := by
  have h : P.X 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row13 (_domain : P.Profile [0] none) : 1*(P.X 0) + (11/10)*(P.arc 0) ≤ (69957/500000) := by
  have h : P.X 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row23 (_domain : P.Profile [0] none) : 1*(P.Y 0) + (13/40)*(P.arc 0) ≤ (171299/2000000) := by
  have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row25 (_domain : P.Profile [0] none) : 1*(P.Y 0) + (1/2)*(P.arc 0) ≤ (96421/1000000) := by
  have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row27 (_domain : P.Profile [0] none) : 1*(P.Y 0) + (3/4)*(P.arc 0) ≤ (7123/62500) := by
  have h : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row29 (_domain : P.Profile [0] none) : 1*(P.Y 0) + (11/10)*(P.arc 0) ≤ (69957/500000) := by
  have h : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row31 (_domain : P.Profile [0] none) : 1*(P.Y 0) + (8/5)*(P.arc 0) ≤ (71129/400000) := by
  have h : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row39 (_domain : P.Profile [0] none) : 1*(P.X 1) + (13/40)*(P.arc 1) ≤ (171299/2000000) := by
  have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row41 (_domain : P.Profile [0] none) : 1*(P.X 1) + (1/2)*(P.arc 1) ≤ (96421/1000000) := by
  have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row43 (_domain : P.Profile [0] none) : 1*(P.X 1) + (3/4)*(P.arc 1) ≤ (7123/62500) := by
  have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row45 (_domain : P.Profile [0] none) : 1*(P.X 1) + (11/10)*(P.arc 1) ≤ (69957/500000) := by
  have h : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row47 (_domain : P.Profile [0] none) : 1*(P.X 1) + (8/5)*(P.arc 1) ≤ (71129/400000) := by
  have h : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row59 (_domain : P.Profile [0] none) : 1*(P.Y 1) + (3/4)*(P.arc 1) ≤ (7123/62500) := by
  have h : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row61 (_domain : P.Profile [0] none) : 1*(P.Y 1) + (11/10)*(P.arc 1) ≤ (69957/500000) := by
  have h : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row67 (_domain : P.Profile [0] none) : 1*(P.X 2) + (1/10)*(P.arc 2) ≤ (76823/1000000) := by
  have h : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row69 (_domain : P.Profile [0] none) : 1*(P.X 2) + (21/100)*(P.arc 2) ≤ (80157/1000000) := by
  have h : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021
