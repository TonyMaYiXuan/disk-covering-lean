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

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound14 : (21239/50000) ≤ theta P Finset.univ 7 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo23 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi24 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have lo29 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have lo30 : -(point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).1]
  have hi31 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi32 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo34 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi37 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi38 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have hi41 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi42 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo46 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo50 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi53 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi57 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo60 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have lo61 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo64 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi66 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (5776047/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (6250003/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (23863841/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (58199/25000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (3290067/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (32316429/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (33882151/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (3329791/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (8210881/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (32259283/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (31728441/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (18059953/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (13084247/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (584241/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (14253439/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (1889979/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row465 P domain) (by norm_num : (0 : ℝ) ≤ (164433/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (1889979/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row585 P domain) (by norm_num : (0 : ℝ) ≤ (164433/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (1359341/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (177343/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (40121/156250)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (35607/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (35607/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (83443/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (83443/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (81661/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (81661/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1143 P domain) (by norm_num : (0 : ℝ) ≤ (54791/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (1541/400000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1191 P domain) (by norm_num : (0 : ℝ) ≤ (54791/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (1541/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (150681/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (150681/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (2040613/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1411 P domain) (by norm_num : (0 : ℝ) ≤ (24373/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (24783/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (1016997/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1585 P domain) (by norm_num : (0 : ℝ) ≤ (242313/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1601 P domain) (by norm_num : (0 : ℝ) ≤ (44729/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (24259/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (61/25000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (852691/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (325049/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (1635417/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (6057/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (76441/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1947 P domain) (by norm_num : (0 : ℝ) ≤ (44157/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1963 P domain) (by norm_num : (0 : ℝ) ≤ (154771/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1972 P domain) (by norm_num : (0 : ℝ) ≤ (35529/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2071 P domain) (by norm_num : (0 : ℝ) ≤ (52107/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (17801/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (62383/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (144261/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (1159/80000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (1497779/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (1801527/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (5717/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (211687774994394073704124083296201433703/1252121332736927625856990627938524800000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (22199640685314664698848383909180323849/89437238052637687561213616281323200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (409902164194416537863630666160847634069/1252121332736927625856990627938524800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (66395101887840475981766400037640914509/44718619026318843780606808140661600000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (685937539399860972543283899635293731409/1752969865831698676199786879113934720000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (80766544526108277321926674358494023643/4382424664579246690499467197784836800000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (855283451252295179202126388743249748567/8764849329158493380998934395569673600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (150774756224026394277503718177612252111/1095606166144811672624866799446209200000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1899948411992289778778302785447159718169/8764849329158493380998934395569673600000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (19230861476153144763942154315717997253/626060666368463812928495313969262400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (60645471647704942551868982800887105677/1252121332736927625856990627938524800000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (29890266265872776869404862379818256617/313030333184231906464247656984631200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (218668259663502339557372740951596126651/1252121332736927625856990627938524800000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (206820950969087005702352625992003733417/626060666368463812928495313969262400000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (512749096538185243484458543416330567017/1252121332736927625856990627938524800000000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (17/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (67/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (101/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (17/100000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (207/1000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3396563/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (10654099/200000000000000)))
      (mul_le_mul_of_nonneg_left lo29 (by norm_num : (0 : ℝ) ≤ (5573797/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (2423763/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (48979913/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (6729413/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (915287/40000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (42166427/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi37 (by norm_num : (0 : ℝ) ≤ (87173/3906250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (12461191/250000000000000)))
      (mul_le_mul_of_nonneg_left hi41 (by norm_num : (0 : ℝ) ≤ (1681789/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (22696307/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (12443303/250000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (8586521/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (14622719/250000000000000)))
      (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (7559947/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi53 (by norm_num : (0 : ℝ) ≤ (108516229/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (7933967/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (18368083/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo60 (by norm_num : (0 : ℝ) ≤ (9861009/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (52961/625000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (10651273/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo64 (by norm_num : (0 : ℝ) ≤ (73079/7812500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi66 (by norm_num : (0 : ℝ) ≤ (37074879/500000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (10071899/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (157411/4000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (32258469/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

theorem bound15 : theta P Finset.univ 7 ≤ (43601/100000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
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
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo23 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo32 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo34 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi37 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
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
  have hi61 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo64 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo68 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (10900833/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (25039/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (775461/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1490273/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (3105741/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (1174949/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (81259/125000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (7118637/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (1936153/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (202553/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (1696179/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (8803851/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (9544061/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (29339/80000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (325133/500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (325133/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (1118299/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (1118299/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (204663/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (68277/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (68277/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (291353/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (291353/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (67921/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1042 P domain) (by norm_num : (0 : ℝ) ≤ (119179/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (67921/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1090 P domain) (by norm_num : (0 : ℝ) ≤ (119179/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (42289/1250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (42289/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (360913/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (360913/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (163779/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (55023/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1443 P domain) (by norm_num : (0 : ℝ) ≤ (21917/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (113179/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (349191/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (289437/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1700 P domain) (by norm_num : (0 : ℝ) ≤ (41593/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (36863/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (35321/625000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (326187/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (15409/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1838 P domain) (by norm_num : (0 : ℝ) ≤ (25019/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (255697/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (256667/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (127309/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2085 P domain) (by norm_num : (0 : ℝ) ≤ (6421/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (30861/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (309923/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (15009/1000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (740861/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (427003/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (23797/400000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2344 P domain) (by norm_num : (0 : ℝ) ≤ (1743/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (17068236539816392150167956711235064523/1182866834244840920887024332145464800000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (660893784536927016464074750018772963/591433417122420460443512166072732400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (14424661401668684084311657711159972671/1182866834244840920887024332145464800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (22028893263018217471787742073047247183/295716708561210230221756083036366200000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (76214569470466032053253626476723689899/236573366848968184177404866429092960000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (210759725588092354546276588726642298809/591433417122420460443512166072732400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (405773002205442170975313370242087079021/1182866834244840920887024332145464800000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (9055987339468712348445650378987296079/21122622040086445015839720216883300000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (491388842039505353395716614012091061827/1182866834244840920887024332145464800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (201077879282709358928385406080956661871/591433417122420460443512166072732400000000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (77281861918935235947906200990143161029/236573366848968184177404866429092960000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (123385821159689519836583113711769911157/295716708561210230221756083036366200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (359510152243531449140390214421335646031/1182866834244840920887024332145464800000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (180021708291877683448825572506792068597/591433417122420460443512166072732400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (462583651037496920869113771016933098597/1182866834244840920887024332145464800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (17/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (31/40000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (17/100000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/6250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (33/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1606963/50000000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (1015589/125000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (8001473/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (1977233/500000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (3678377/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (53350117/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi37 (by norm_num : (0 : ℝ) ≤ (1557217/62500000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (38569501/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi41 (by norm_num : (0 : ℝ) ≤ (12769359/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (1468787/62500000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (11685249/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (4397059/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (7495383/250000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (367217/62500000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (35375777/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (9250479/250000000000000)))
      (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (7490287/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (363763/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (6664399/500000000000000)))
      (mul_le_mul_of_nonneg_left lo64 (by norm_num : (0 : ℝ) ≤ (2538371/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (8160357/500000000000000)))
      (mul_le_mul_of_nonneg_left lo68 (by norm_num : (0 : ℝ) ≤ (135111/25000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (17296367/500000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (2793643/250000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

theorem bound18 : (55729/100000) ≤ theta P Finset.univ 9 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have lo5 : -P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.1]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi23 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi29 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have hi30 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi32 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi34 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo38 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo42 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi46 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo49 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo53 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi57 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo60 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have lo61 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo62 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi72 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (553081/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (9705971/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (608389/400000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (6064769/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (4281137/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (14331993/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (13749311/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (361803/156250)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (22572709/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (23588831/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (23006149/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (4508509/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (11671209/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (5144327/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (291341/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (5727363/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (713761/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row465 P domain) (by norm_num : (0 : ℝ) ≤ (81997/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (713761/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row585 P domain) (by norm_num : (0 : ℝ) ≤ (81997/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (512299/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row827 P domain) (by norm_num : (0 : ℝ) ≤ (218447/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (377881/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (12471/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (12471/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (467603/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (467603/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (467603/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (467603/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1143 P domain) (by norm_num : (0 : ℝ) ≤ (64613/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1191 P domain) (by norm_num : (0 : ℝ) ≤ (64613/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (64613/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (64613/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (315551/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1411 P domain) (by norm_num : (0 : ℝ) ≤ (6077/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (24717/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (383279/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1589 P domain) (by norm_num : (0 : ℝ) ≤ (554509/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1603 P domain) (by norm_num : (0 : ℝ) ≤ (675127/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (4839/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (4867/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (141727/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (8587/62500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (1021973/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (212141/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (107091/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (71307/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (2796/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2071 P domain) (by norm_num : (0 : ℝ) ≤ (149783/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (73131/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2096 P domain) (by norm_num : (0 : ℝ) ≤ (6011/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2193 P domain) (by norm_num : (0 : ℝ) ≤ (10053/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (64613/2000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (109293/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (564107/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (532573/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (98059/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (572890844534322866594453695910066103669/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (386580666193776190377165403122766517709/2365733668489681841774048664290929600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1446578553938718263269017649439185887167/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (387492611494316762025786581562629363519/1182866834244840920887024332145464800000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (206721081928259951689040841320717105039/675923905282766240506871046940265600000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (83560294442051972337499478506797630649/2365733668489681841774048664290929600000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (33149898969125569484878153321871670451/4731467336979363683548097328581859200000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (12133607674033396578896274777679150127/118286683424484092088702433214546480000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (685614794814565377315728101442632936829/4731467336979363683548097328581859200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (20786419165666842080840317374042499449/94629346739587273670961946571637184000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1712738179834507986556702711895777824199/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (243095985227854769665852149719771439749/1182866834244840920887024332145464800000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (772113453058189564503531488543618827247/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (8264799160076050808720337159277402149/2365733668489681841774048664290929600000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (183740889533077412542436436016912127451/4731467336979363683548097328581859200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (11/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (93/200000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (141/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (49/200000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (297/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (2048351/62500000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (36721067/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi29 (by norm_num : (0 : ℝ) ≤ (56977319/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (44644133/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (1913403/100000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (4445639/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (57775347/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (1165029/40000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (8771583/250000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (12875253/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (1455843/100000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (6372021/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (3537311/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (38402021/500000000000000)))
      (mul_le_mul_of_nonneg_left lo49 (by norm_num : (0 : ℝ) ≤ (64613/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (47959723/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (5740187/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (9131417/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo60 (by norm_num : (0 : ℝ) ≤ (16151963/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (1103667/50000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (5063719/500000000000000)))
      (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (214571/7812500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (270141/3906250000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (7705729/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (6840377/100000000000000)))
      (mul_le_mul_of_nonneg_left hi72 (by norm_num : (0 : ℝ) ≤ (14478443/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

theorem bound19 : theta P Finset.univ 9 ≤ (28427/50000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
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
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo23 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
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
  have hi50 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo53 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi57 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo60 : -radiusAt P 3 ≤ 0 := by linarith only [(radiusAt_bounds P 3).1]
  have hi61 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo62 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo64 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi66 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (6057181/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (124439/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (7543321/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (571579/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (482151/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (12139603/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (12413369/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (348429/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (1685289/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (312197/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (3368379/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (4231257/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (4853451/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (5676737/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (270117/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (1977059/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (1574733/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (553009/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (553009/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (3881/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (422229/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (523287/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (523287/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (111649/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (111649/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (111649/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (111649/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (297769/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (297769/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (635323/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (635323/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (404211/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (218763/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1443 P domain) (by norm_num : (0 : ℝ) ≤ (87139/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (7259/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1589 P domain) (by norm_num : (0 : ℝ) ≤ (5251/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1603 P domain) (by norm_num : (0 : ℝ) ≤ (25573/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (106363/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1667 P domain) (by norm_num : (0 : ℝ) ≤ (3619/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (81159/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (272053/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (175281/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (707997/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (94899/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1824 P domain) (by norm_num : (0 : ℝ) ≤ (47239/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1838 P domain) (by norm_num : (0 : ℝ) ≤ (29961/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (26603/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (213631/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (15843/312500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2085 P domain) (by norm_num : (0 : ℝ) ≤ (2557/50000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (543253/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (136391/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (987047/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (7054/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2342 P domain) (by norm_num : (0 : ℝ) ≤ (93137/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2344 P domain) (by norm_num : (0 : ℝ) ≤ (693/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (61528003888936149971248099011241680163/408445996240388156028216194140374400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (30679960717002549654443350108682819803/204222998120194078014108097070187200000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (61191838979074048646525301423489599049/408445996240388156028216194140374400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (980193109110833908561023110559462181/20422299812019407801410809707018720000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (5620123775544520556823267571028641218121/2859121973682717092197513358982620800000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (156039054321528307098971411761496101991/1429560986841358546098756679491310400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (310901531458539259561413031965859920083/2859121973682717092197513358982620800000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (36748296768245731025396601247270178523/357390246710339636524689169872827600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (58561959392289698713328603684205828857/571824394736543418439502671796524160000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (17236988592801591387809467042318785351/204222998120194078014108097070187200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (980168420876346631807358151164615147/11669885606868233029377605546867840000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (10613714453303750232403462009314994797/102111499060097039007054048535093600000000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1442175734245134664430829829346498631/408445996240388156028216194140374400000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (10347785799054103067686144624287825517/204222998120194078014108097070187200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (20317110480861660129810728959337829523/408445996240388156028216194140374400000000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (11/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (9/50000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (83/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (131/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (29/100000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (173/500000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (22450621/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (50480387/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi29 (by norm_num : (0 : ℝ) ≤ (5682943/125000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (10732643/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (26211187/500000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (1261107/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (12475731/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (2739453/250000000000000)))
      (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (15146091/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (6202377/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi41 (by norm_num : (0 : ℝ) ≤ (1304089/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (8234779/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (2073421/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (3472483/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (7983129/200000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (13386919/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo53 (by norm_num : (0 : ℝ) ≤ (20492549/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (39566409/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi57 (by norm_num : (0 : ℝ) ≤ (36774929/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo60 (by norm_num : (0 : ℝ) ≤ (18628339/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (4038747/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (55576179/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo64 (by norm_num : (0 : ℝ) ≤ (3600449/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi66 (by norm_num : (0 : ℝ) ≤ (11091199/250000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (83713/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (3841539/125000000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (22620511/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016
