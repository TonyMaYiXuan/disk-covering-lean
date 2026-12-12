module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010
open DiskCovering.Geometry.Basic (dot sqNorm vsub)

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

theorem row464 : (30438071/50000000)*((point P domain 0).1) + (-39667667/50000000)*((point P domain 0).2) + (-30438071/50000000)*((point P domain 16).1) + (39667667/50000000)*((point P domain 16).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 16) (point P domain 0)
    ((-30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm]) (Z_ear P (domain.1 0 (by decide)) 0 (by decide))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row465 : (35355339/50000000)*((point P domain 0).1) + (-35355339/50000000)*((point P domain 0).2) + (-35355339/50000000)*((point P domain 16).1) + (35355339/50000000)*((point P domain 16).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 16) (point P domain 0)
    ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm]) (Z_ear P (domain.1 0 (by decide)) 0 (by decide))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row584 : (-30438071/50000000)*((point P domain 4).1) + (39667667/50000000)*((point P domain 4).2) + (30438071/50000000)*((point P domain 16).1) + (-39667667/50000000)*((point P domain 16).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 16) (point P domain 4)
    ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_ear P (domain.1 0 (by decide)) 2 (by decide))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row585 : (-35355339/50000000)*((point P domain 4).1) + (35355339/50000000)*((point P domain 4).2) + (35355339/50000000)*((point P domain 16).1) + (-35355339/50000000)*((point P domain 16).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 16) (point P domain 4)
    ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm]) (Z_ear P (domain.1 0 (by decide)) 2 (by decide))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row738 : (92387953/100000000)*((point P domain 3).1) + (38268343/100000000)*((point P domain 3).2) + (-92387953/100000000)*((point P domain 4).1) + (-38268343/100000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row827 : (4330127/5000000)*((point P domain 4).1) + (-49999999/100000000)*((point P domain 4).2) + (-4330127/5000000)*((point P domain 5).1) + (49999999/100000000)*((point P domain 5).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 4) (point P domain 5)
    ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 4)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row828 : (92387953/100000000)*((point P domain 4).1) + (-38268343/100000000)*((point P domain 4).2) + (-92387953/100000000)*((point P domain 5).1) + (38268343/100000000)*((point P domain 5).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 4) (point P domain 5)
    ((92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 4)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row836 : (39667667/50000000)*((point P domain 5).1) + (30438071/50000000)*((point P domain 5).2) + (-39667667/50000000)*((point P domain 6).1) + (-30438071/50000000)*((point P domain 6).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 5) (point P domain 6)
    ((39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 5)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row884 : (39667667/50000000)*((point P domain 6).1) + (30438071/50000000)*((point P domain 6).2) + (-39667667/50000000)*((point P domain 7).1) + (-30438071/50000000)*((point P domain 7).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 6) (point P domain 7)
    ((39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 6)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row939 : (99999999/100000000)*((point P domain 7).2) + (-99999999/100000000)*((point P domain 8).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 7) (point P domain 8)
    (0,(99999999/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 7)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row987 : (99999999/100000000)*((point P domain 8).2) + (-99999999/100000000)*((point P domain 9).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 8) (point P domain 9)
    (0,(99999999/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 8)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1041 : (-35355339/50000000)*((point P domain 9).1) + (35355339/50000000)*((point P domain 9).2) + (35355339/50000000)*((point P domain 10).1) + (-35355339/50000000)*((point P domain 10).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 9) (point P domain 10)
    ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 9)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1042 : (-39667667/50000000)*((point P domain 9).1) + (30438071/50000000)*((point P domain 9).2) + (39667667/50000000)*((point P domain 10).1) + (-30438071/50000000)*((point P domain 10).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 9) (point P domain 10)
    ((-39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 9)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1089 : (-35355339/50000000)*((point P domain 10).1) + (35355339/50000000)*((point P domain 10).2) + (35355339/50000000)*((point P domain 11).1) + (-35355339/50000000)*((point P domain 11).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 10) (point P domain 11)
    ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 10)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1090 : (-39667667/50000000)*((point P domain 10).1) + (30438071/50000000)*((point P domain 10).2) + (39667667/50000000)*((point P domain 11).1) + (-30438071/50000000)*((point P domain 11).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 10) (point P domain 11)
    ((-39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 10)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1143 : (-99999999/100000000)*((point P domain 11).1) + (99999999/100000000)*((point P domain 12).1) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 11) (point P domain 12)
    ((-99999999/100000000),0) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 11)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1144 : (-49572243/50000000)*((point P domain 11).1) + (-13052619/100000000)*((point P domain 11).2) + (49572243/50000000)*((point P domain 12).1) + (13052619/100000000)*((point P domain 12).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 11) (point P domain 12)
    ((-49572243/50000000),(-13052619/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 11)
  dsimp only [dot,vsub] at h
  linarith only [h]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010
