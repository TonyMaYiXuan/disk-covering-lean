module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block049
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034
public import DiskCovering.N25.Lower.B15.ShellChord.Physical
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block056

theorem actual_check : ((fun q : ℚ => decide (q≤0))) ((-150912934699857367238376604741757197/80429246936681777732325000000000000000)) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound0 : False := by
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
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi26 : (point P domain 1).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).1).2]
  have lo27 : -(point P domain 1).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 1).2).1]
  have lo30 : -(point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).1]
  have hi31 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo44 : -(point P domain 10).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 10).1).1]
  have hi45 : (point P domain 10).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 10).2).2]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have hi59 : radiusAt P 1 ≤ 5 := by linarith only [(radiusAt_bounds P 1).2]
  have hi61 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (304101439/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (851807777/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (851807777/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (424418019/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (408571591/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (6338571/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (843916951/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (843916951/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (817146469/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (6337779/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (212208841/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (425903563/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (425903563/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (43972981/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (43972981/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block049.row589 P domain) (by norm_num : (0 : ℝ) ≤ (471301/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row649 P domain) (by norm_num : (0 : ℝ) ≤ (9481117/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row697 P domain) (by norm_num : (0 : ℝ) ≤ (9481117/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block049.row709 P domain) (by norm_num : (0 : ℝ) ≤ (471301/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (2276209/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (3798399/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (3798399/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (1013037/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (1013037/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (4519757/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1056 P domain) (by norm_num : (0 : ℝ) ≤ (189/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (4519383/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (4052179/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (4052179/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (3798429/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (3798429/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (2276209/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041.row1426 P domain) (by norm_num : (0 : ℝ) ≤ (25341787/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (1464731/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1433 P domain) (by norm_num : (0 : ℝ) ≤ (123799/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042.row1550 P domain) (by norm_num : (0 : ℝ) ≤ (25341787/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1561 P domain) (by norm_num : (0 : ℝ) ≤ (123799/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1562 P domain) (by norm_num : (0 : ℝ) ≤ (1464731/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (1424519/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (547503/156250)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1695 P domain) (by norm_num : (0 : ℝ) ≤ (2778121/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1698 P domain) (by norm_num : (0 : ℝ) ≤ (4293483/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (54193/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1815 P domain) (by norm_num : (0 : ℝ) ≤ (1739829/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (1640997/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row1941 P domain) (by norm_num : (0 : ℝ) ≤ (3308537/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (3282051/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row2066 P domain) (by norm_num : (0 : ℝ) ≤ (421/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row2067 P domain) (by norm_num : (0 : ℝ) ≤ (330817/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (3468379/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row2197 P domain) (by norm_num : (0 : ℝ) ≤ (695937/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (227923/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (35040209/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row2323 P domain) (by norm_num : (0 : ℝ) ≤ (20280647/2500000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055.row2326 P domain) (by norm_num : (0 : ℝ) ≤ (9170217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (720071915141139066529011/29824630061163738619000000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (55809593764403966213254497/12332484530291205918956500000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (707118661350529940446001091/24664969060582411837913000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (720071915141139066529011/7456157515290934654750000000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (720071915141139066529011/5964926012232747723800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (5338138786596190425959533/14912315030581869309500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (11396349488333519918448077/29824630061163738619000000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (105807251543032252687899/266291339831819094812500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (9588021081844377505673699/29824630061163738619000000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (1453643595342044936684527/2982463006116373861900000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (15256507868561588433374281/29824630061163738619000000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (3537795608614729640399539/7456157515290934654750000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (2124464907085722518303881/4260661437309105517000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (603145552357322511740353/1147101156198605331500000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (16401856276431524371778189/29824630061163738619000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (317/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (49/80000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (131/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (19/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (27/500000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (3603337/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (3018967/125000000000000)))
      (mul_le_mul_of_nonneg_left hi26 (by norm_num : (0 : ℝ) ≤ (16145211/500000000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo27 (by norm_num : (0 : ℝ) ≤ (34563/100000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo30 (by norm_num : (0 : ℝ) ≤ (34563/100000000000000)))
      (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (16145211/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (3018967/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (3603337/125000000000000)))
      (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (3051627/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (134853/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (16099473/500000000000000)))
      (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (5632713/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (1868799089/125000000000000)))
      (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (5761465921/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo44 (by norm_num : (0 : ℝ) ≤ (7470101367/500000000000000)))
      (mul_le_mul_of_nonneg_left hi45 (by norm_num : (0 : ℝ) ≤ (5725707723/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (47521387/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (53126647/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (13438353/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (36995193/500000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (16176917/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (50389/50000000000000)))
      (mul_le_mul_of_nonneg_left hi59 (by norm_num : (0 : ℝ) ≤ (212613/7812500000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (212613/7812500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (1361911/20000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (879511/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (62585657/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (5716699/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (1229083/100000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (13508293/250000000000000))))))))))
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block056
