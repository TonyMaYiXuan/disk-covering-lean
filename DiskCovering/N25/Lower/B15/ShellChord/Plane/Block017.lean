module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound22 : (34519/50000) ≤ theta P Finset.univ 11 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo23 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi24 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi29 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have hi30 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi32 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi34 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo38 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi41 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi42 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi46 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo50 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi53 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi54 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo57 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo60 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have hi61 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo62 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo64 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi66 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi72 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (2400021/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (1693819/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (5181891/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (825723/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (357671/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (1870021/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (8753821/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (2037637/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (7554263/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (172179/100000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row197 P domain) (by norm_num : (0 : ℝ) ≤ (1097873/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (12230123/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (16102237/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (1016799/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (184289/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (149071/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (2141213/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (232637/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row465 P domain) (by norm_num : (0 : ℝ) ≤ (83911/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (232637/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row585 P domain) (by norm_num : (0 : ℝ) ≤ (83911/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (334917/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (48723/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (593297/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (310251/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (310251/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (290823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (290823/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (290823/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (290823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (272611/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (272611/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1246 P domain) (by norm_num : (0 : ℝ) ≤ (272611/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1294 P domain) (by norm_num : (0 : ℝ) ≤ (272611/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (1084287/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1411 P domain) (by norm_num : (0 : ℝ) ≤ (199/80000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (12647/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (25057/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1585 P domain) (by norm_num : (0 : ℝ) ≤ (74627/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1601 P domain) (by norm_num : (0 : ℝ) ≤ (27551/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (619/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (24903/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (959097/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (928359/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (711931/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (6597/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (266419/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (44349/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (111293/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (123411/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (49947/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2193 P domain) (by norm_num : (0 : ℝ) ≤ (51941/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (26081/1250000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (12641/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (324523/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (335281/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (216277/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (160025117813200967161817389916077819541/5346558090786680962409349981297500896000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1171961434588856859968152315536771321973/13366395226966702406023374953243752240000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (3887720149289422604063522312566696190187/26732790453933404812046749906487504480000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (31777108861129009027765078608716722547087/33415988067416756015058437383109380600000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (9226689105020362118022763081740912335407/133663952269667024060233749532437522400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (7095687824454891599596738856510020224101/66831976134833512030116874766218761200000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (6472389248351238778557389305554272716997/133663952269667024060233749532437522400000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1042918949648343364309611430041096243169/16707994033708378007529218691554690300000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (89195028089743213405829004694714602021/19094850324238146294319107076062503200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (139786203066480505977361027621386255021/13366395226966702406023374953243752240000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (849909359148670585122735253912824391717/26732790453933404812046749906487504480000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (415712616155598800758184586526627992239/6683197613483351203011687476621876120000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (533368699340763605955281036950915067197/26732790453933404812046749906487504480000000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1061190412127573833301727601658102876831/13366395226966702406023374953243752240000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (992899058973516069525997894160608851903/26732790453933404812046749906487504480000000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (57/200000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (33/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (33/250000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (21/125000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (4789747/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (6358619/250000000000000)))
      (mul_le_mul_of_nonneg_left hi29 (by norm_num : (0 : ℝ) ≤ (127533/4000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (753319/20000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (47414291/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (24563699/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (1614749/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (3680069/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (39341473/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (1051909/500000000000000)))
      (mul_le_mul_of_nonneg_left hi41 (by norm_num : (0 : ℝ) ≤ (415649/15625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (2161237/200000000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (3916311/125000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (30560433/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (1766573/62500000000000)))
      (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (9909411/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi53 (by norm_num : (0 : ℝ) ≤ (4979679/250000000000000)))
      (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (260963/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo57 (by norm_num : (0 : ℝ) ≤ (17937653/500000000000000)))
      (mul_le_mul_of_nonneg_left lo60 (by norm_num : (0 : ℝ) ≤ (91849/15625000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (1045897/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (47200981/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo64 (by norm_num : (0 : ℝ) ≤ (150761/31250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi66 (by norm_num : (0 : ℝ) ≤ (1475197/250000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (1737591/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (1800549/62500000000000)))
      (mul_le_mul_of_nonneg_left hi72 (by norm_num : (0 : ℝ) ≤ (122451/3125000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound23 : theta P Finset.univ 11 ≤ (35053/50000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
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
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo23 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi24 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi29 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have hi30 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have hi31 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo32 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo33 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi34 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo38 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi41 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi42 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo46 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi50 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo53 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi57 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo60 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have lo61 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo64 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi70 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (1116433/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (288839/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (213561/400000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (5246307/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (45563/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (748847/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (3191481/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (6671801/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (2782641/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (14490883/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (4837597/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (216611/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (1018469/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row217 P domain) (by norm_num : (0 : ℝ) ≤ (2746043/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (158521/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (4183669/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (4183669/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (1035609/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (1035609/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (709647/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (14927/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (1380093/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (89617/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (89617/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (336021/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (336021/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (336021/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (336021/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (89617/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (89617/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (912/15625)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (912/15625))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (151861/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (203111/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1443 P domain) (by norm_num : (0 : ℝ) ≤ (10113/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (265463/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1585 P domain) (by norm_num : (0 : ℝ) ≤ (632501/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1601 P domain) (by norm_num : (0 : ℝ) ≤ (58377/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (1809/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (3639/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (937019/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (909353/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (330619/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1824 P domain) (by norm_num : (0 : ℝ) ≤ (125489/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (6739/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (19239/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1947 P domain) (by norm_num : (0 : ℝ) ≤ (256207/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (257179/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (305161/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2085 P domain) (by norm_num : (0 : ℝ) ≤ (19239/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (211021/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2201 P domain) (by norm_num : (0 : ℝ) ≤ (120931/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2211 P domain) (by norm_num : (0 : ℝ) ≤ (416801/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (921149/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (232341/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2344 P domain) (by norm_num : (0 : ℝ) ≤ (3217/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3889069790159136702029242343710792554871/267327904539334048120467499064875044800000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (6320615386903121355865471983519200070551/133663952269667024060233749532437522400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (21393391757453348721432645590366007727333/267327904539334048120467499064875044800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (694930833114574877090195845522863665173/2673279045393340481204674990648750448000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (4986489845704233984289756113043337952987/38189700648476292588638214152125006400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (105351305737103725121653863111083380028259/133663952269667024060233749532437522400000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (201950450490560344233606024598839152470287/267327904539334048120467499064875044800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (23588522801331571461599708147832479455947/33415988067416756015058437383109380600000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (35991204285401093136619192711866445612269/53465580907866809624093499812975008960000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (89657061945486030680756944876878471982229/133663952269667024060233749532437522400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (170561962907324955351812188130429336378227/267327904539334048120467499064875044800000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (33553033731620216885402320885456418057071/66831976134833512030116874766218761200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (125459973942833761531907581918498064642053/267327904539334048120467499064875044800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (8838261828324338635011560358349964038711/133663952269667024060233749532437522400000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (8924362673001571260321419093372320491191/267327904539334048120467499064875044800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (9/62500000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (63/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (189/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (137/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (59/250000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (19310381/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (452653/25000000000000)))
      (mul_le_mul_of_nonneg_left hi29 (by norm_num : (0 : ℝ) ≤ (22534511/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (13110989/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (1550689/62500000000000)))
      (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (1684297/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (586397/20000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (3390659/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (1268399/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (36377891/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi41 (by norm_num : (0 : ℝ) ≤ (31367651/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (796709/62500000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (30770211/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (5142171/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (56163661/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (20392953/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (20497/3125000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (3004633/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (2490043/125000000000000)))
      (mul_le_mul_of_nonneg_left lo60 (by norm_num : (0 : ℝ) ≤ (44132351/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (2443239/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (56370607/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo64 (by norm_num : (0 : ℝ) ≤ (11277/244140625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (11428709/500000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (82051/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi70 (by norm_num : (0 : ℝ) ≤ (3446943/500000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (4162709/125000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound26 : (20629/25000) ≤ theta P Finset.univ 13 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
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
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi23 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi31 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo32 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo33 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi34 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi37 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi38 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo42 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi45 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi46 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo49 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have hi50 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo53 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi57 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo61 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo62 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi66 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi70 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi72 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (299419/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (3049143/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1937089/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (3576801/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (3342721/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (1165827/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (71369/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (1372747/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (2448117/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (897083/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (3890661/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (1335033/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (1212507/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (83663/125000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (297377/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (7883787/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (480411/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row465 P domain) (by norm_num : (0 : ℝ) ≤ (143603/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (480411/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row585 P domain) (by norm_num : (0 : ℝ) ≤ (143603/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (28351/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (106669/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (6861/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (6861/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (205803/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (205803/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (205803/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (205803/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (48229/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (48229/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1246 P domain) (by norm_num : (0 : ℝ) ≤ (48229/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1294 P domain) (by norm_num : (0 : ℝ) ≤ (48229/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (743517/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1410 P domain) (by norm_num : (0 : ℝ) ≤ (42571/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (43287/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (123451/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (114657/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (354803/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (86291/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (53183/1250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (10331/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (186737/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (188533/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (3923/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (31503/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (87333/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (176727/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2193 P domain) (by norm_num : (0 : ℝ) ≤ (3359/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (39923/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (147651/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (33671/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (82693/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (450741/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (3061/100000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (35198562010338703673810017233581959473/675923905282766240506871046940265600000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (19806443199313594153496797213189068393/337961952641383120253435523470132800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (6289601540987953277168167374167759157/96560557897538034358124435277180800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (55482006734475584657346917491033937147/168980976320691560126717761735066400000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1326362009296975034904765807026271915351/946293467395872736709619465716371840000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (423640851322202908496350724402881127693/2365733668489681841774048664290929600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (878181973362425209424986489155335496577/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (101488500457407351105088695293888823641/591433417122420460443512166072732400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (842808274377278201272994602700683830319/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (15674745282676998323285591355256159481/67592390528276624050687104694026560000000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (161161777215058467866039490745357772123/675923905282766240506871046940265600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (40533686116170914460642331230794042527/168980976320691560126717761735066400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (166549068852972142475752902115972347421/675923905282766240506871046940265600000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (84704965635538594231598235409345142687/337961952641383120253435523470132800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (241416646187642297147067152705513022687/675923905282766240506871046940265600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (79/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (231/250000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (63/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (41/100000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/20000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (123/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (99/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (7298433/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (62683083/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (8801611/500000000000000)))
      (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (7721051/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (3088719/40000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (1565679/200000000000000)))
      (mul_le_mul_of_nonneg_left hi37 (by norm_num : (0 : ℝ) ≤ (53307419/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (12222503/500000000000000)))
      (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (18752361/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (3958941/500000000000000)))
      (mul_le_mul_of_nonneg_left hi45 (by norm_num : (0 : ℝ) ≤ (28374267/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (2868081/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo49 (by norm_num : (0 : ℝ) ≤ (5199751/200000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (223067/5000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (4113129/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (609029/25000000000000)))
      (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (44356987/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (644003/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (134627/3125000000000)))
      (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (2201273/31250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi66 (by norm_num : (0 : ℝ) ≤ (1830287/100000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (26552931/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi70 (by norm_num : (0 : ℝ) ≤ (18199921/500000000000000)))
      (mul_le_mul_of_nonneg_left hi72 (by norm_num : (0 : ℝ) ≤ (45321733/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P]

theorem bound27 : theta P Finset.univ 13 ≤ (20859/25000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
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
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi23 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo29 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have lo30 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi32 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo34 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo38 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have hi42 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi45 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have lo46 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi50 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo53 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo57 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi60 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have hi61 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi66 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have lo68 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (16929581/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (152443/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (5181/6250)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (11598709/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (73389/80000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (21382107/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (4422057/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (22720057/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (5831073/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1495879/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (2444231/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (12526041/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (14980303/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (4260009/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (7070057/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (7070057/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (307839/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (307839/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (266847/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (2083763/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (25669/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (25669/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (192493/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (192493/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1042 P domain) (by norm_num : (0 : ℝ) ≤ (25669/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1090 P domain) (by norm_num : (0 : ℝ) ≤ (25669/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1143 P domain) (by norm_num : (0 : ℝ) ≤ (107349/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1191 P domain) (by norm_num : (0 : ℝ) ≤ (107349/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (279861/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (279861/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (15547/125000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (108703/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1443 P domain) (by norm_num : (0 : ℝ) ≤ (85399/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (49851/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1579 P domain) (by norm_num : (0 : ℝ) ≤ (191/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1585 P domain) (by norm_num : (0 : ℝ) ≤ (19027/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1601 P domain) (by norm_num : (0 : ℝ) ≤ (43903/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (3819/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (3841/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (1252001/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (1184933/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (330017/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (8733/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (8817/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1947 P domain) (by norm_num : (0 : ℝ) ≤ (60401/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (6859/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (8817/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2071 P domain) (by norm_num : (0 : ℝ) ≤ (6707/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2085 P domain) (by norm_num : (0 : ℝ) ≤ (135311/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (244941/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2201 P domain) (by norm_num : (0 : ℝ) ≤ (6127/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2211 P domain) (by norm_num : (0 : ℝ) ≤ (246187/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (1157421/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (978267/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (235671/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2345 P domain) (by norm_num : (0 : ℝ) ≤ (6791/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (743680443963428154355141244642897375141/4649180948510157358616826070693479040000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (16633767430407925668189080379322897749/92983618970203147172336521413869580800000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (454778204226348676602084186220044495759/4649180948510157358616826070693479040000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (2216895959846866763283510131843951783637/5811476185637696698271032588366848800000000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (9998852345251810722786367472093164897053/23245904742550786793084130353467395200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (1860888752038294006430021894478208658419/11622952371275393396542065176733697600000000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (6486407616116507337440020695919394398383/23245904742550786793084130353467395200000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (694196193096453883119514674958531655391/2905738092818848349135516294183424400000000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (5993609182556471710227681271284490804673/23245904742550786793084130353467395200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (2728179964199865654632084103568070108229/11622952371275393396542065176733697600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (5896399566184571954535732078752377778003/23245904742550786793084130353467395200000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (305520358185653829540139267109411863739/1162295237127539339654206517673369760000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (262017872059916689442973968552178993453/929836189702031471723365214138695808000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (710875860693497055972011567842094564021/2324590474255078679308413035346739520000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1333743793830025982889710361360941615733/4649180948510157358616826070693479040000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (203/2000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/1562500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (97/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (19/200000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (100648993/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (94069289/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo29 (by norm_num : (0 : ℝ) ≤ (4093191/125000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (1026007/20000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (11906369/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (33779567/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (5347313/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (1268159/250000000000000)))
      (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (5531113/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (22690903/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (5531113/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (22690903/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi45 (by norm_num : (0 : ℝ) ≤ (2518061/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (68796399/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (34063653/500000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (7973593/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (24164369/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (175589/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo57 (by norm_num : (0 : ℝ) ≤ (26068211/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi60 (by norm_num : (0 : ℝ) ≤ (2797487/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (1563759/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (36267727/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (79077/1562500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi66 (by norm_num : (0 : ℝ) ≤ (786993/25000000000000)))
      (mul_le_mul_of_nonneg_left lo68 (by norm_num : (0 : ℝ) ≤ (41236101/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (31274779/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (8707287/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017
