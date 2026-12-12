module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031
open DiskCovering.Geometry.Basic (dot sqNorm vsub)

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

theorem row1159 : (-99999999/100000000)*((point P domain 12).1) + (99999999/100000000)*((point P domain 13).1) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 12) (point P domain 13)
    ((-99999999/100000000),0) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 12)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1160 : (-49572243/50000000)*((point P domain 12).1) + (-13052619/100000000)*((point P domain 12).2) + (49572243/50000000)*((point P domain 13).1) + (13052619/100000000)*((point P domain 13).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 12) (point P domain 13)
    ((-49572243/50000000),(-13052619/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 12)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1214 : (-30438071/50000000)*((point P domain 13).1) + (-39667667/50000000)*((point P domain 13).2) + (30438071/50000000)*((point P domain 14).1) + (39667667/50000000)*((point P domain 14).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 13) (point P domain 14)
    ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 13)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1215 : (-49999999/100000000)*((point P domain 13).1) + (-4330127/5000000)*((point P domain 13).2) + (49999999/100000000)*((point P domain 14).1) + (4330127/5000000)*((point P domain 14).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 13) (point P domain 14)
    ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 13)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1262 : (-30438071/50000000)*((point P domain 14).1) + (-39667667/50000000)*((point P domain 14).2) + (30438071/50000000)*((point P domain 15).1) + (39667667/50000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 14) (point P domain 15)
    ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 14)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1263 : (-49999999/100000000)*((point P domain 14).1) + (-4330127/5000000)*((point P domain 14).2) + (49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 14) (point P domain 15)
    ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 14)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1318 : (-38268343/100000000)*((point P domain 0).1) + (92387953/100000000)*((point P domain 0).2) + (38268343/100000000)*((point P domain 15).1) + (-92387953/100000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 15) (point P domain 0)
    ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 15)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1319 : (-49999999/100000000)*((point P domain 0).1) + (4330127/5000000)*((point P domain 0).2) + (49999999/100000000)*((point P domain 15).1) + (-4330127/5000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 15) (point P domain 0)
    ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 15)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1320 : (-30438071/50000000)*((point P domain 0).1) + (39667667/50000000)*((point P domain 0).2) + (30438071/50000000)*((point P domain 15).1) + (-39667667/50000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 15) (point P domain 0)
    ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 15)
  dsimp only [dot,vsub] at h
  linarith only [h]

omit domain in
theorem row1348 (_domain : P.Profile [0] none) : 14*(P.X 0) + 16*(P.arc 0) + -1*(radiusAt P 0) ≤ (-18837/500000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨5,by decide⟩) (by decide)
  change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 0+((14 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1352 (_domain : P.Profile [0] none) : 3*(P.X 0) + 24*(P.arc 0) + -1*(radiusAt P 0) ≤ (45681/1000000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨9,by decide⟩) (by decide)
  change (((-45681/1000000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1353 (_domain : P.Profile [0] none) : 7*(P.X 0) + 24*(P.arc 0) + -1*(radiusAt P 0) ≤ (76147/500000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨10,by decide⟩) (by decide)
  change (((-76147/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 0+((7 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1354 (_domain : P.Profile [0] none) : 14*(P.X 0) + 24*(P.arc 0) + -1*(radiusAt P 0) ≤ (28419/62500) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨11,by decide⟩) (by decide)
  change (((-28419/62500) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 0+((14 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1358 (_domain : P.Profile [0] none) : 3*(P.X 0) + 35*(P.arc 0) + -1*(radiusAt P 0) ≤ (830607/1000000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨15,by decide⟩) (by decide)
  change (((-830607/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1359 (_domain : P.Profile [0] none) : 7*(P.X 0) + 35*(P.arc 0) + -1*(radiusAt P 0) ≤ (116077/125000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨16,by decide⟩) (by decide)
  change (((-116077/125000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 0+((7 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1360 (_domain : P.Profile [0] none) : 14*(P.X 0) + 35*(P.arc 0) + -1*(radiusAt P 0) ≤ (1209429/1000000) := by
  have z := shell_plane P 0 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨17,by decide⟩) (by decide)
  change (((-1209429/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 0+((14 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1379 (_domain : P.Profile [0] none) : 24*(P.Y 7) + 9*(P.arc 7) + -1*(radiusAt P 0) ≤ (260857/1000000) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨3,by decide⟩) (by decide)
  change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+((24 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031
