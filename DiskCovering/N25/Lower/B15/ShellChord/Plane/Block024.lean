module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024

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

omit domain in
theorem row203 (_domain : P.Profile [0] none) : 1*(P.X 6) + (3/4)*(P.arc 6) ≤ (7123/62500) := by
  have h : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row213 (_domain : P.Profile [0] none) : 1*(P.Y 6) + (21/100)*(P.arc 6) ≤ (80157/1000000) := by
  have h : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row215 (_domain : P.Profile [0] none) : 1*(P.Y 6) + (13/40)*(P.arc 6) ≤ (171299/2000000) := by
  have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row217 (_domain : P.Profile [0] none) : 1*(P.Y 6) + (1/2)*(P.arc 6) ≤ (96421/1000000) := by
  have h : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row219 (_domain : P.Profile [0] none) : 1*(P.Y 6) + (3/4)*(P.arc 6) ≤ (7123/62500) := by
  have h : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row227 (_domain : P.Profile [0] none) : 1*(P.X 7) + (1/10)*(P.arc 7) ≤ (76823/1000000) := by
  have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row229 (_domain : P.Profile [0] none) : 1*(P.X 7) + (21/100)*(P.arc 7) ≤ (80157/1000000) := by
  have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row231 (_domain : P.Profile [0] none) : 1*(P.X 7) + (13/40)*(P.arc 7) ≤ (171299/2000000) := by
  have h : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row233 (_domain : P.Profile [0] none) : 1*(P.X 7) + (1/2)*(P.arc 7) ≤ (96421/1000000) := by
  have h : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at h
  linarith only [h]

omit domain in
theorem row243 (_domain : P.Profile [0] none) : 1*(P.Y 7) + (1/10)*(P.arc 7) ≤ (76823/1000000) := by
  have h : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row245 (_domain : P.Profile [0] none) : 1*(P.Y 7) + (21/100)*(P.arc 7) ≤ (80157/1000000) := by
  have h : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row247 (_domain : P.Profile [0] none) : 1*(P.Y 7) + (13/40)*(P.arc 7) ≤ (171299/2000000) := by
  have h : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row249 (_domain : P.Profile [0] none) : 1*(P.Y 7) + (1/2)*(P.arc 7) ≤ (96421/1000000) := by
  have h : P.Y 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 false
  push_cast at h
  linarith only [h]

omit domain in
theorem row251 (_domain : P.Profile [0] none) : 1*(P.Y 7) + (3/4)*(P.arc 7) ≤ (7123/62500) := by
  have h : P.Y 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 false
  push_cast at h
  linarith only [h]

theorem row315 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + 1*(P.X 2) + 1*(P.Y 7) + (3/4)*(P.arc 2) + (3/4)*(P.arc 7) ≤ (49609/125000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

theorem row317 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + 1*(P.Y 1) + 1*(P.X 2) + 1*(P.Y 7) + (11/10)*(P.arc 2) + (11/10)*(P.arc 7) ≤ (430547/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

theorem row386 : 1*(P.X 0) + 1*(P.Y 0) + 1*(P.X 1) + (5/2)*(P.Y 1) + (3/2)*(P.Y 7) + (1/2)*(P.arc 1) + (1/2)*(P.arc 7) ≤ (443269/1000000) := by
  have ear0 := domain.1 0 (by decide)
  have h : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B15.ShellChord.Physical.ear_price P 1 0 ear0 true true
  push_cast at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024
