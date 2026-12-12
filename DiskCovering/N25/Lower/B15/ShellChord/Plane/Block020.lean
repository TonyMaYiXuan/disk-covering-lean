module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013
public import DiskCovering.N25.Lower.B15.ShellChord.Physical
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block020

theorem actual_check : ((fun q : ℚ => decide (q≤0))) ((-24739305216464812660485613380409543644423/357630931502423181766610125000000000000000)) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound0 : False := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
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
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo32 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo34 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have hi38 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo42 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo46 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo50 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi53 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi54 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have hi60 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo68 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi70 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (664608601/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (186056769/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (188242291/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (12090779/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (765059943/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (771614719/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (328678659/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (114257401/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (154258947/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (154258947/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (782195019/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (782195019/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (98160771/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (413172631/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (186056769/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (186056769/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (31547341/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (31547341/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (8824549/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (1332487/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (16639783/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (12481127/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (12481127/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (85679/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (85679/78125))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (2924887/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (31547341/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (33979481/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row1586 P domain) (by norm_num : (0 : ℝ) ≤ (8824549/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (13959877/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row1723 P domain) (by norm_num : (0 : ℝ) ≤ (2571977/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row1724 P domain) (by norm_num : (0 : ℝ) ≤ (75275843/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1824 P domain) (by norm_num : (0 : ℝ) ≤ (821123/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (2465613/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row1844 P domain) (by norm_num : (0 : ℝ) ≤ (10717787/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (8947999/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row1968 P domain) (by norm_num : (0 : ℝ) ≤ (8954447/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (9982777/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row2093 P domain) (by norm_num : (0 : ℝ) ≤ (1004663/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2193 P domain) (by norm_num : (0 : ℝ) ≤ (382639/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (9268107/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row2222 P domain) (by norm_num : (0 : ℝ) ≤ (1004663/1000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (6402939/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (5499207/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row2349 P domain) (by norm_num : (0 : ℝ) ≤ (36242909/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019.row2350 P domain) (by norm_num : (0 : ℝ) ≤ (23484839/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (347711810053959614518173613699/114441898080775418165315240000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (347711810053959614518173613699/57220949040387709082657620000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1043135430161878843554520841097/114441898080775418165315240000000000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (12513540418680728373497926153699/28610474520193854541328810000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (10080374696955374621701975645699/22888379616155083633063048000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (6478571768141853595028958114903/57220949040387709082657620000000000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1801347389461392510791391802301/16348842582967916880759320000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1257308020484610115229803550301/14305237260096927270664405000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (9710752353822921307320254788709/114441898080775418165315240000000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (2482454574884298992299349354097/57220949040387709082657620000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (923439467942927674016105018899/22888379616155083633063048000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1465105155253050038821274070199/28610474520193854541328810000000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (5512708810958240540766922667097/114441898080775418165315240000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (24894710368651776920570960851/1167774470211994062911380000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (13536159614151456340229304549699/114441898080775418165315240000000000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (103/200000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (277/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (63/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (29/400000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (21/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (49/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (253/1000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (26968563/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (8274691/500000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (73751681/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (153033/6250000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (22378593/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (20388523/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (57203447/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (32244413/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (3913729/125000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (9195647/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (2500659/100000000000000)))
      (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (3341351/125000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi53 (by norm_num : (0 : ℝ) ≤ (613279/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (8637107/250000000000000)))
      (mul_le_mul_of_nonneg_left hi60 (by norm_num : (0 : ℝ) ≤ (113679/100000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (1358343/50000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (419087/125000000000000)))
      (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (10999553/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo68 (by norm_num : (0 : ℝ) ≤ (272081/20000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi70 (by norm_num : (0 : ℝ) ≤ (187817/25000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (8513521/1000000000000000))))))))))
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block020
