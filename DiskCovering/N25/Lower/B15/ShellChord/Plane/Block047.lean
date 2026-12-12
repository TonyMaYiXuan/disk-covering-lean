module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound18 : (55377/100000) ≤ theta P Finset.univ 9 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have lo5 : -P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have lo10 : -P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo26 : -(point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).1]
  have lo27 : -(point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).1]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have lo31 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi59 : radiusAt P 1 ≤ 5 := by linarith only [(radiusAt_bounds P 1).2]
  have hi61 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (12785829/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (299493/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (980227/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (258619/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (700529/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (6488051/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (844521/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (16373181/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (19079899/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (18562661/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (2260793/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (8784553/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (672839/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (97469/625000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (97469/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row590 P domain) (by norm_num : (0 : ℝ) ≤ (22099/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (95679/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (95679/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row710 P domain) (by norm_num : (0 : ℝ) ≤ (10673/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (762007/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (343811/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (402019/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (343811/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (402019/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (206403/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (206403/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (161253/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (161253/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (32021/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (32021/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (60031/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (60031/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (706261/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (184021/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (272907/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (8403/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (16821/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (179937/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (188531/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (189721/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (142733/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1551 P domain) (by norm_num : (0 : ℝ) ≤ (78747/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (366513/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (69809/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (17593/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (140197/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (33867/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (13809/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (656819/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1814 P domain) (by norm_num : (0 : ℝ) ≤ (14193/200000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1823 P domain) (by norm_num : (0 : ℝ) ≤ (7849/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (324239/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1936 P domain) (by norm_num : (0 : ℝ) ≤ (252221/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1941 P domain) (by norm_num : (0 : ℝ) ≤ (97813/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2034 P domain) (by norm_num : (0 : ℝ) ≤ (70199/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2061 P domain) (by norm_num : (0 : ℝ) ≤ (43881/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2070 P domain) (by norm_num : (0 : ℝ) ≤ (117677/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (54681/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2189 P domain) (by norm_num : (0 : ℝ) ≤ (27497/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (445543/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2308 P domain) (by norm_num : (0 : ℝ) ≤ (2413/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (136547/1000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (155190992075937381489165775015009/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (7299300743276115367825881370523/54223769652246336916593622880000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (127185573495122578643570662841341/542237696522463369165936228800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (16363968282553878281541774177/237407047514213384048133200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (155159286823121512988640996639739/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (2409566440185493909107510092413/10844753930449267383318724576000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (174670888071636120420687353756761/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (74305086315278446520598871391929/67779712065307921145742028600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (594409486932342660213509197391543/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (225205228462141773228636744505747/271118848261231684582968114400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (90075850666879726901198343053521/108447539304492673833187245760000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (87992257082769650253890885275969/135559424130615842291484057200000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (406161594393440025980875390239987/542237696522463369165936228800000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (197136600866059091416282259026289/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (448465767794479607797876367188689/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (33/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (59/40000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (67/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (23/40000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (77/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (51/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (63/500000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (2014609/200000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (16364847/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo26 (by norm_num : (0 : ℝ) ≤ (7025713/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo27 (by norm_num : (0 : ℝ) ≤ (17105863/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (21875791/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (13775497/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (8681633/250000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (1830591/100000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (2865651/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (1073267/15625000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (9946093/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (8397031/100000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (7218909/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (4528647/40000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (11278139/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (4053329/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (886211/20000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (20324703/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (3126757/500000000000000)))
      (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (111279989/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (21137727/500000000000000)))
      (mul_le_mul_of_nonneg_left hi59 (by norm_num : (0 : ℝ) ≤ (31983427/500000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (7014731/500000000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (12404903/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (2996569/200000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (2990031/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (56923411/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (10408889/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (27936911/500000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (1776137/200000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

theorem bound19 : theta P Finset.univ 9 ≤ (28183/50000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have lo5 : -P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have lo10 : -P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi26 : (point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).2]
  have lo27 : -(point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).1]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have hi31 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo59 : -radiusAt P 1 ≤ 0 := by linarith only [(radiusAt_bounds P 1).1]
  have lo61 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (11886537/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (7579/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (1477759/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (2212267/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (11568981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (585877/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (12225187/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (1028021/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (2563689/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (2890201/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (424731/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (2025407/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (4558461/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (969/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (2987/20000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (2987/20000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row588 P domain) (by norm_num : (0 : ℝ) ≤ (324367/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (90869/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (90869/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row708 P domain) (by norm_num : (0 : ℝ) ≤ (33581/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (80157/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (736243/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (526769/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (526769/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (14049/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (14049/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (125357/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (125357/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (668657/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (668657/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (206111/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (518487/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (206111/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (518487/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (1458043/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (1391/200000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (97/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (35153/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (6149/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1427 P domain) (by norm_num : (0 : ℝ) ≤ (19227/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (348089/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (179053/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (22523/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (207/31250)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1630 P domain) (by norm_num : (0 : ℝ) ≤ (285433/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (354507/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (202287/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (427481/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (96329/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (14139/156250))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (29989/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (241283/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (452821/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1935 P domain) (by norm_num : (0 : ℝ) ≤ (229419/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (286237/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (143547/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (73951/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2188 P domain) (by norm_num : (0 : ℝ) ≤ (166151/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2189 P domain) (by norm_num : (0 : ℝ) ≤ (214637/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (607009/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (480479/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2319 P domain) (by norm_num : (0 : ℝ) ≤ (113039/1250000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (2094894789402578282817375141017/14084096013570477121193148800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (49713454725172277329326309001/7042048006785238560596574400000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (582189725921191868033636070261/14084096013570477121193148800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (6946518732851636457498408364921/24647168023748334962088010400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (36716393088300986040732500915871/19717734418998667969670408320000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (16222265176328573308186477443403/49294336047496669924176020800000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (27356979590758567590383771544647/98588672094993339848352041600000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (3700146748851840255118947834431/12323584011874167481044005200000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (34372490438415476999797603493289/98588672094993339848352041600000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (905589633488350024548873706689/3098501122985504966662492736000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1819905678051875926795133134667/5342243315492249942521539200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (912321647481268883192723669849/3521024003392619280298287200000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (4330903225296611955463183367659/14084096013570477121193148800000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (13234445483091451564742961066639/49294336047496669924176020800000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (31240207413783658088331942951119/98588672094993339848352041600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (13/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (13/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (213/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (67/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (63/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (123/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (581/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (32534749/1000000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (14836827/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi26 (by norm_num : (0 : ℝ) ≤ (57289057/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo27 (by norm_num : (0 : ℝ) ≤ (2741281/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (2971311/62500000000000)))
      (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (685083/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (14895321/250000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (4868401/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (9879609/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (18742147/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (23380897/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (2217213/62500000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (22585257/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (3030129/500000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (9733647/250000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (63415749/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (9890377/250000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (29603623/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (40005873/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (16429729/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (1187663/500000000000000)))
      (mul_le_mul_of_nonneg_left lo59 (by norm_num : (0 : ℝ) ≤ (24196957/500000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (1325399/62500000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (32274197/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (208043/12500000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (18200229/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (800737/62500000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (1615079/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (1020399/25000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (42671063/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

theorem bound22 : (34317/50000) ≤ theta P Finset.univ 11 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi26 : (point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).2]
  have lo27 : -(point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).1]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have hi31 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo59 : -radiusAt P 1 ≤ 0 := by linarith only [(radiusAt_bounds P 1).1]
  have lo61 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (11886537/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (1477759/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (7579/78125)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (227923/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2025407/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (424731/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (2890201/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (2563689/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1028021/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (12225187/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (585877/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (11568981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (2212267/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (2649619/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (2987/20000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (2987/20000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row590 P domain) (by norm_num : (0 : ℝ) ≤ (33581/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (90869/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (90869/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row710 P domain) (by norm_num : (0 : ℝ) ≤ (324367/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (1458043/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (518487/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (206111/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (518487/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (206111/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (668657/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (668657/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (125357/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (125357/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (14049/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (14049/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (526769/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (526769/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (736243/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (80157/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (285433/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (207/31250)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (354507/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (179053/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (22523/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (6149/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1551 P domain) (by norm_num : (0 : ℝ) ≤ (19227/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (348089/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (97/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (1391/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (35153/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (607009/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (801291/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (558101/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (73951/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (429273/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1812 P domain) (by norm_num : (0 : ℝ) ≤ (166151/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (286237/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1936 P domain) (by norm_num : (0 : ℝ) ≤ (143547/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (452821/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2061 P domain) (by norm_num : (0 : ℝ) ≤ (229419/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2157 P domain) (by norm_num : (0 : ℝ) ≤ (29989/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2189 P domain) (by norm_num : (0 : ℝ) ≤ (241283/5000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (202287/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (427481/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (389521/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2319 P domain) (by norm_num : (0 : ℝ) ≤ (552353/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (26860981315585676379092380682039/98588672094993339848352041600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (2980826194394509841319660698591/49294336047496669924176020800000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (4001753864349810781098422262341/98588672094993339848352041600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1788775843038569814676878428941/24647168023748334962088010400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (17838303150563997331400173446871/19717734418998667969670408320000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1431150287433305285963855492869/7042048006785238560596574400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (12137135339006148920199671875007/98588672094993339848352041600000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1601810127825712140869006702279/12323584011874167481044005200000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (14774379547044906028492952753073/98588672094993339848352041600000000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (21573396321208481283506502873447/542237696522463369165936228800000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1848733611749950299541797035147/30985011229855049666624927360000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (621839632844920103455938258361/24647168023748334962088010400000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (527460006940471512282853898603/98588672094993339848352041600000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (547341765022931559510082225401/49294336047496669924176020800000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1284807459300855457473495639423/14084096013570477121193148800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (19/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (7/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (123/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (63/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (67/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (213/200000000)))
      (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (4868401/200000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (14895321/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi26 (by norm_num : (0 : ℝ) ≤ (685083/50000000000000)))
      (mul_le_mul_of_nonneg_left lo27 (by norm_num : (0 : ℝ) ≤ (2971311/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (2741281/200000000000000)))
      (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (57289057/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (14836827/250000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (32534749/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (1866579/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (7727809/125000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (1988247/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (89561507/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (63415749/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (9733647/250000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (3030129/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (22585257/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (2217213/62500000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (23380897/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (38207113/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (24228181/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (32274197/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo59 (by norm_num : (0 : ℝ) ≤ (1325399/62500000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (24196957/500000000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (1187663/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (491903/40000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (58615903/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (1615079/125000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (800737/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (18200229/500000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (4368029/100000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound23 : theta P Finset.univ 11 ≤ (69623/100000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have lo5 : -P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have lo10 : -P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have lo26 : -(point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).1]
  have lo27 : -(point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).1]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have lo31 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi59 : radiusAt P 1 ≤ 5 := by linarith only [(radiusAt_bounds P 1).2]
  have hi61 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (1278583/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (980227/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (299493/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (8784553/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (3617269/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (18562661/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (190799/100000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (16373181/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (16890419/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (1622013/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (7005291/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row231 P domain) (by norm_num : (0 : ℝ) ≤ (258619/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (97469/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (97469/625000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row588 P domain) (by norm_num : (0 : ℝ) ≤ (10673/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (95679/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (95679/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row708 P domain) (by norm_num : (0 : ℝ) ≤ (22099/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (184021/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (706261/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (60031/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (60031/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (32021/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (32021/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (161253/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (161253/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (206403/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (206403/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (402019/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (343811/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (402019/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (343811/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (762007/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (69809/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (17593/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (142733/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1427 P domain) (by norm_num : (0 : ℝ) ≤ (78747/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (366513/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (188531/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (189721/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (16821/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1630 P domain) (by norm_num : (0 : ℝ) ≤ (272907/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (8403/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (179937/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (445543/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (1175559/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1698 P domain) (by norm_num : (0 : ℝ) ≤ (15619/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (54681/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (27497/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (70199/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (225109/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1935 P domain) (by norm_num : (0 : ℝ) ≤ (59783/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (324239/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2055 P domain) (by norm_num : (0 : ℝ) ≤ (24453/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (252221/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (656819/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2183 P domain) (by norm_num : (0 : ℝ) ≤ (813037/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2188 P domain) (by norm_num : (0 : ℝ) ≤ (5089/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (140197/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2314 P domain) (by norm_num : (0 : ℝ) ≤ (13809/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2319 P domain) (by norm_num : (0 : ℝ) ≤ (33867/250000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (90397678851536278217212047850011/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (13399447750232709603852369670261/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (7366147663828981219573226129/542237696522463369165936228800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (50201265310532546843064156344227/135559424130615842291484057200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (198667313857024718559671177727561/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (1146008886450405158855608212653/7746252807463762416656231840000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (107638130055645449847561885199059/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (11586132184869141606958333884491/67779712065307921145742028600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (120106565483070221583335981389277/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (1717085146260660597276889887709/7327536439492748231972111200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (20051607835031927201913107824763/108447539304492673833187245760000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (21399422061339981606593971647429/135559424130615842291484057200000000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (8311454320177548242672368039481/77462528074637624166562318400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (17630503789974873060364358010949/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (62067269228078994309653028588549/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (63/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (37/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (13/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (141/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (133/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (117/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (257/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (47/200000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (1830591/100000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (8681633/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo26 (by norm_num : (0 : ℝ) ≤ (13775497/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo27 (by norm_num : (0 : ℝ) ≤ (21875791/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (17105863/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (7025713/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (16364847/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (2014609/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (52253353/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (26350317/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (20324703/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (886211/20000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (4103047/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (1269957/500000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (5322727/200000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (35562181/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (1322917/31250000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (7908147/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (1073267/15625000000000)))
      (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (2865651/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (12404903/250000000000000)))
      (mul_le_mul_of_nonneg_left hi59 (by norm_num : (0 : ℝ) ≤ (7014731/500000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (31983427/500000000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (21137727/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (21668427/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (27936911/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (433067/200000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (8737549/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (57066197/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (2996569/200000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047
