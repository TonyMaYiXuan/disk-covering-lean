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

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound10 : (1769/6250) ≤ theta P Finset.univ 5 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi26 : (point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).2]
  have hi27 : (point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).2]
  have hi30 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have hi31 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo59 : -radiusAt P 1 ≤ 0 := by linarith only [(radiusAt_bounds P 1).1]
  have lo61 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (130262/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (226781/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (1187887/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (11841187/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (11528007/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (2226807/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (21641709/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (20631983/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (20005623/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (18284883/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (17658523/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (8333887/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (16041413/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (1458049/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (14757/80000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (14757/80000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row590 P domain) (by norm_num : (0 : ℝ) ≤ (208159/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (22531/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (22531/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row710 P domain) (by norm_num : (0 : ℝ) ≤ (402133/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (112603/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (56743/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (56743/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (56743/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (56743/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (75667/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (75667/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (325001/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (12247/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (325001/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (12247/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (415011/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (415011/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (357007/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (10899/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (131851/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (36451/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1401 P domain) (by norm_num : (0 : ℝ) ≤ (295167/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (559/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1427 P domain) (by norm_num : (0 : ℝ) ≤ (527/25000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (223383/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (49667/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1551 P domain) (by norm_num : (0 : ℝ) ≤ (46033/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (215771/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (84537/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (42609/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (650013/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (15969/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (103883/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (26989/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (108573/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (10441/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (89443/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1935 P domain) (by norm_num : (0 : ℝ) ≤ (259907/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (413/15625)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2055 P domain) (by norm_num : (0 : ℝ) ≤ (60503/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (34963/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (344843/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2188 P domain) (by norm_num : (0 : ℝ) ≤ (173863/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (1348711/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (225307/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2318 P domain) (by norm_num : (0 : ℝ) ≤ (157459/2500000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (17630221089856505944509576561/477742463896443497062498880000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (8425061321077710117076418261087/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (10934971400512729757079333033731/542237696522463369165936228800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (4814816699701727619173252699/597178079870554371328123600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (116086480642129268071556176391/2388712319482217485312494400000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (136107776894461516197691263113/1194356159741108742656247200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (155745617182851724354142643741/2388712319482217485312494400000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (34446055986117386728929868677/298589039935277185664061800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (56852820461584219188778358133/341244617068888212187499200000000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (26900242003905785411641491209/170622308534444106093749600000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (8970119015469299576611758429/82369390326973016734913600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (5525216349367933111230284787/85311154267222053046874800000000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (38236121176230819073208091551/2388712319482217485312494400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (31970865767241496958992884369/238871231948221748531249440000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (88421990602913082015987680241/477742463896443497062498880000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (9/5000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/400000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/1600000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (173/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (59/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (31/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (59/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (827/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (76697013/1000000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (8208769/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi26 (by norm_num : (0 : ℝ) ≤ (69832331/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi27 (by norm_num : (0 : ℝ) ≤ (44904353/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (309411/100000000000000)))
      (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (7358007/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (7558329/500000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (8883007/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (21915273/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (7546063/500000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (1067077/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (1717553/500000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (984277/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (15166829/500000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (568119/12500000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (918267/25000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (45869629/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (65829331/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (4571677/500000000000000)))
      (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (21895211/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (21972663/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo59 (by norm_num : (0 : ℝ) ≤ (55318579/500000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (18865223/250000000000000)))
      (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (8609361/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (585357/7812500000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (15661499/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (4735161/125000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (3462509/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (8773663/250000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (6224473/200000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

theorem bound11 : theta P Finset.univ 5 ≤ (7341/25000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have lo10 : -P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo26 : -(point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).1]
  have hi27 : (point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).2]
  have hi30 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have lo31 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi59 : radiusAt P 1 ≤ 5 := by linarith only [(radiusAt_bounds P 1).2]
  have hi61 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (10978193/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (118053/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (90011/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (619691/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row121 P domain) (by norm_num : (0 : ℝ) ≤ (40459/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (142887/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (445897/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (356147/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (4277999/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (4897689/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (1486671/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (3283187/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (195769/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (195769/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row588 P domain) (by norm_num : (0 : ℝ) ≤ (81863/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (45867/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (45867/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row708 P domain) (by norm_num : (0 : ℝ) ≤ (169501/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (1078467/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (421399/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (353179/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (353179/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (749347/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (749347/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (749347/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (749347/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (335923/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (335923/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (25191/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (25191/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (1501943/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (4301/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (83637/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (84311/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (174597/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (351399/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (45189/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (181897/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (71873/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1630 P domain) (by norm_num : (0 : ℝ) ≤ (65403/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (54179/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1657 P domain) (by norm_num : (0 : ℝ) ≤ (31447/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (143219/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (964719/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (142077/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (182469/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (128297/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (123473/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1812 P domain) (by norm_num : (0 : ℝ) ≤ (13929/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (571813/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1936 P domain) (by norm_num : (0 : ℝ) ≤ (22941/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (270683/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2061 P domain) (by norm_num : (0 : ℝ) ≤ (6857/125000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2157 P domain) (by norm_num : (0 : ℝ) ≤ (1971/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (13091/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2189 P domain) (by norm_num : (0 : ℝ) ≤ (576927/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (95109/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (897501/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (260169/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2318 P domain) (by norm_num : (0 : ℝ) ≤ (960381/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (44807307916086093721572601530183/216895078608985347666374491520000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (18273949734148545360764433061627/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (3285173567522573824276579310353/154925056149275248333124636800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (4147744926896457469330502260103/271118848261231684582968114400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1559671419069588444576004230700113/1084475393044926738331872457600000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (24074643716064411227153935716319/542237696522463369165936228800000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (754137431408743887414453031637/1084475393044926738331872457600000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (591996424821820560829605821737/27111884826123168458296811440000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1024693069945208144522305383607/30985011229855049666624927360000000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (423785047926065923954452538127/9858867209499333984835204160000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (457413918334062941346509054061/216895078608985347666374491520000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (3314052994968878298519705734409/54223769652246336916593622880000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1347389091684491695785838678491/216895078608985347666374491520000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (7797225306965019055723070042441/108447539304492673833187245760000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (3685627725739016613153155825737/216895078608985347666374491520000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (41/80000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (129/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (73/500000000)))
      (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (4188353/40000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (21511141/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo26 (by norm_num : (0 : ℝ) ≤ (52828373/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi27 (by norm_num : (0 : ℝ) ≤ (653893/40000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (51673989/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (48793953/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (1942157/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (5396373/125000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (47952769/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (4019559/250000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (13575899/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (639309/31250000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (33682941/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (1675539/125000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (1544669/125000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (3822673/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (22422969/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (6637527/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (14045031/500000000000000)))
      (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (6854163/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (7772681/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi59 (by norm_num : (0 : ℝ) ≤ (14438013/500000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (26913939/500000000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (5253583/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (7112399/125000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (47808321/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (216337/20000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (42489/1562500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (73574999/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (16081911/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

theorem bound14 : (4209/10000) ≤ theta P Finset.univ 7 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo26 : -(point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).1]
  have hi27 : (point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).2]
  have hi30 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have lo31 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo59 : -radiusAt P 1 ≤ 0 := by linarith only [(radiusAt_bounds P 1).1]
  have lo61 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (3795177/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (334009/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (273739/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1253373/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (464371/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (5167743/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (11310071/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (11022527/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (2688257/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (20930967/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (20319787/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (9872349/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (9499309/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (18423529/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (2994999/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (1842819/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (1842819/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row590 P domain) (by norm_num : (0 : ℝ) ≤ (161473/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (87389/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (87389/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row710 P domain) (by norm_num : (0 : ℝ) ≤ (155971/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row794 P domain) (by norm_num : (0 : ℝ) ≤ (730863/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (106619/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (3267/80000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (3267/80000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (149481/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (87037/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (87037/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (323917/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (42731/312500))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (135533/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (37387/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (599/80000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (12517/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (86097/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (86641/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1551 P domain) (by norm_num : (0 : ℝ) ≤ (166327/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (66951/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (77617/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1658 P domain) (by norm_num : (0 : ℝ) ≤ (39121/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (1372829/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (391161/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (52853/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (279383/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1812 P domain) (by norm_num : (0 : ℝ) ≤ (63559/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1817 P domain) (by norm_num : (0 : ℝ) ≤ (305347/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (57033/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1936 P domain) (by norm_num : (0 : ℝ) ≤ (14301/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2034 P domain) (by norm_num : (0 : ℝ) ≤ (227/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (53401/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (14301/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (161821/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2188 P domain) (by norm_num : (0 : ℝ) ≤ (81587/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (140469/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (182517/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2318 P domain) (by norm_num : (0 : ℝ) ≤ (178187/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (77216880421908034936101398933/313976662722908725631694400000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (4820624122787222398329723243/156988331361454362815847200000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (19520809869043533928862640193/313976662722908725631694400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1153087350369436448043670991/15698833136145436281584720000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (12841923610899308527522243047/313976662722908725631694400000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (38308923787127893392549596137/156988331361454362815847200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (86497409197724875917302385981/313976662722908725631694400000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (19053736816651344598247535461/39247082840363590703961800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (26182357976877794671002807479/62795332544581745126338880000000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (127489529922732580514667448143937/271118848261231684582968114400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (38863008967028039708664258831409/77462528074637624166562318400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (40137618688699060187905904629/78494165680727181407923600000000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (170430036378265329883826812223/313976662722908725631694400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (66570669589118462457364490453/156988331361454362815847200000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (143020900801706014046932174613/313976662722908725631694400000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/8000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (13/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (99/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (57/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (109/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (33151593/1000000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (5414581/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo26 (by norm_num : (0 : ℝ) ≤ (9722581/500000000000000)))
      (mul_le_mul_of_nonneg_left hi27 (by norm_num : (0 : ℝ) ≤ (18032243/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (29112943/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (5798371/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (23544501/500000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (38292343/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (2599047/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (50999871/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (28768181/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (2877369/200000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (9034353/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (7593543/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (7593543/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (9034353/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (1423911/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (30647431/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (6540301/100000000000000)))
      (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (229499/25000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (2076093/31250000000000)))
      (mul_le_mul_of_nonneg_left lo59 (by norm_num : (0 : ℝ) ≤ (13180533/250000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (1646563/100000000000000)))
      (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (20549809/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (13653577/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (9577277/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (3175857/62500000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (3175857/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (1051787/250000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (52672167/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

theorem bound15 : theta P Finset.univ 7 ≤ (1348/3125) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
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
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi26 : (point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).2]
  have hi27 : (point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).2]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have lo31 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo59 : -radiusAt P 1 ≤ 0 := by linarith only [(radiusAt_bounds P 1).1]
  have hi61 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (10329919/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (598893/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (1825319/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (3370783/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2822133/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (2269263/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (5166059/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (1177713/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (3258049/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (1350661/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (4362961/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (7691817/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (8555533/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (4591533/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (728497/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (728497/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row588 P domain) (by norm_num : (0 : ℝ) ≤ (37599/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (16853/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (16853/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row708 P domain) (by norm_num : (0 : ℝ) ≤ (77851/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (469761/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (90589/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (175297/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (175297/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (175297/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (175297/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (328639/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (328639/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (328639/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (328639/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (37289/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (6227/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (37289/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (6227/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (88371/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (16939/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (42689/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (80191/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1431 P domain) (by norm_num : (0 : ℝ) ≤ (32279/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (4151/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (10443/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (73033/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1630 P domain) (by norm_num : (0 : ℝ) ≤ (25153/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (62867/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1657 P domain) (by norm_num : (0 : ℝ) ≤ (302683/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (564309/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (226261/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (162271/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1692 P domain) (by norm_num : (0 : ℝ) ≤ (1149517/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (33351/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1811 P domain) (by norm_num : (0 : ℝ) ≤ (268333/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (300163/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row1936 P domain) (by norm_num : (0 : ℝ) ≤ (150531/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (250779/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (25153/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (78899/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2189 P domain) (by norm_num : (0 : ℝ) ≤ (317399/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (92319/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (212859/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2313 P domain) (by norm_num : (0 : ℝ) ≤ (444973/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043.row2318 P domain) (by norm_num : (0 : ℝ) ≤ (467523/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (52717479246959414414890788546791/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (20798311323076804547507785965889/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (50732569411198779410032992251627/542237696522463369165936228800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (47261824323148020956704625353173/135559424130615842291484057200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (489802106215304901609160373506819/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (4516953412916654169042106209559/54223769652246336916593622880000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (54305480894211712005438482415439/542237696522463369165936228800000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (10362473519841442232374377489991/67779712065307921145742028600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (3173646031854369247379739318613/18697851604222874798825387200000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (6435930973559167318973161723539/38731264037318812083281159200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (19847796078974702556128336889879/108447539304492673833187245760000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (24502810039579545114139544221111/135559424130615842291484057200000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (161370956575609687688169220084293/542237696522463369165936228800000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (73726147058824127598199005209111/271118848261231684582968114400000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (156588240882693425511415430738071/542237696522463369165936228800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (9/20000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (9/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (157/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (83/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (23/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (43/500000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (338169/7812500000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (23796969/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi26 (by norm_num : (0 : ℝ) ≤ (2392667/62500000000000)))
      (mul_le_mul_of_nonneg_left hi27 (by norm_num : (0 : ℝ) ≤ (537943/31250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (26998807/500000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (5405249/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (63147367/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (10342129/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (36708593/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (1152473/40000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (281689/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (2064669/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (22746579/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (3942147/125000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (23150671/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (108029/1953125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (17670059/250000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (8951099/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (27194587/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (96792041/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (27444319/500000000000000)))
      (mul_le_mul_of_nonneg_left lo59 (by norm_num : (0 : ℝ) ≤ (1269427/50000000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (1877641/31250000000000)))
      (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (18175987/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (71882207/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (50094379/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (9301967/250000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (1090821/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (26115663/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (11735043/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046
