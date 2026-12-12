module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000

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

theorem row0 : -1*(P.arc 1) + -1*(P.arc 2) + -1*(P.arc 3) + -1*(P.arc 4) + -1*(P.arc 5) + -1*(P.arc 6) + -1*(P.arc 7) ≤ (-120331/312500) := by
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0:Fin 8)∈P.repeats := by rw [domain.2]; decide
  have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [P.boundary_count] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  linarith only [h]

theorem row19 : 1*(P.Y 0) + (1/10)*(P.arc 7) ≤ (76823/1000000) := by
  have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  have sameArc_fix : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  rw [sameArc_fix] at h
  push_cast at h
  linarith only [h]

theorem row21 : 1*(P.Y 0) + (21/100)*(P.arc 7) ≤ (80157/1000000) := by
  have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  have sameArc_fix : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  rw [sameArc_fix] at h
  push_cast at h
  linarith only [h]

omit domain in
theorem row39 (_domain : P.Profile [0] (some 0)) : 1*(P.X 1) + (13/40)*(P.arc 1) ≤ (171299/2000000) := by
  have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row41 (_domain : P.Profile [0] (some 0)) : 1*(P.X 1) + (1/2)*(P.arc 1) ≤ (96421/1000000) := by
  have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row43 (_domain : P.Profile [0] (some 0)) : 1*(P.X 1) + (3/4)*(P.arc 1) ≤ (7123/62500) := by
  have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row45 (_domain : P.Profile [0] (some 0)) : 1*(P.X 1) + (11/10)*(P.arc 1) ≤ (69957/500000) := by
  have h : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row47 (_domain : P.Profile [0] (some 0)) : 1*(P.X 1) + (8/5)*(P.arc 1) ≤ (71129/400000) := by
  have h : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row55 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 1) + (13/40)*(P.arc 1) ≤ (171299/2000000) := by
  have h : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row59 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 1) + (3/4)*(P.arc 1) ≤ (7123/62500) := by
  have h : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row61 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 1) + (11/10)*(P.arc 1) ≤ (69957/500000) := by
  have h : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row63 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 1) + (8/5)*(P.arc 1) ≤ (71129/400000) := by
  have h : P.Y 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row69 (_domain : P.Profile [0] (some 0)) : 1*(P.X 2) + (21/100)*(P.arc 2) ≤ (80157/1000000) := by
  have h : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row71 (_domain : P.Profile [0] (some 0)) : 1*(P.X 2) + (13/40)*(P.arc 2) ≤ (171299/2000000) := by
  have h : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row73 (_domain : P.Profile [0] (some 0)) : 1*(P.X 2) + (1/2)*(P.arc 2) ≤ (96421/1000000) := by
  have h : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row75 (_domain : P.Profile [0] (some 0)) : 1*(P.X 2) + (3/4)*(P.arc 2) ≤ (7123/62500) := by
  have h : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row85 (_domain : P.Profile [0] (some 0)) : 1*(P.Y 2) + (21/100)*(P.arc 2) ≤ (80157/1000000) := by
  have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
