module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound10 : (27933/100000) ≤ theta P Finset.univ 5 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (5224541/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (990547/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (1393571/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (917397/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (10917419/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row101 P domain) (by norm_num : (0 : ℝ) ≤ (323699/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (9737697/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (7255941/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (13924359/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (13408201/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (12820679/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (12173533/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (11586011/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (435799/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row217 P domain) (by norm_num : (0 : ℝ) ≤ (2087827/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row231 P domain) (by norm_num : (0 : ℝ) ≤ (2043257/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (827617/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (1005231/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (1005231/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (863211/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (56911/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (56911/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (2041/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (2041/100000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (191319/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (191319/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (191319/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (191319/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (189007/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (659/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (189007/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (659/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (6913/156250)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (100161/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (145241/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (27713/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1392 P domain) (by norm_num : (0 : ℝ) ≤ (41381/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (86029/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (8621/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1635 P domain) (by norm_num : (0 : ℝ) ≤ (268683/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (281609/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (322207/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (297431/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (565781/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (82241/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (166647/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (87/5000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (5477/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (145373/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (146429/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (175439/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (44437/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (57139/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (728971/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (3181/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1224026113731386690569598849761/30332076850108888743284323200000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (631939265625061904245526392757/5055346141684814790547387200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (548176386242070358571810184569/6066415370021777748656864640000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1180833988420305258643343952287/7583019212527222185821080800000000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (56273423552507555539811718789787/30332076850108888743284323200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (2891503490052799140017092630331/15166038425054444371642161600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (759306738071735323627588077151/3370230761123209860364924800000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (618717682160147954258434022167/3791509606263611092910540400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (6000495119821203266681579611033/30332076850108888743284323200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (128733713397769158456835160819/1011069228336962958109477440000000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1879557379462205511990729938267/30332076850108888743284323200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (792494531783852673261384632431/7583019212527222185821080800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (30449336017039524393108042139/777745560259202275468828800000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (214844971560783341910335940799/15166038425054444371642161600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (310552815869860511578730600941/6066415370021777748656864640000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/2500000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (13/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (321/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (437/2000000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (49/100000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (103/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (69/80000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (2248271/100000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (2869483/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (35384649/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (7372371/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (1248619/12500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (5010603/125000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (393679/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (3432769/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (5354759/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (15260383/500000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (2101813/250000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (4126889/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (5711299/500000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (31775003/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (12079303/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (267379/12500000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (8093231/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (62982851/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (19480039/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (8275693/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (1660977/31250000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (48669929/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (1111703/50000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (33637979/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

theorem bound11 : theta P Finset.univ 5 ≤ (7411/25000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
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
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (672689/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (1924603/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (1276063/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (612859/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (620191/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row121 P domain) (by norm_num : (0 : ℝ) ≤ (2214637/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (35527/125000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (1780031/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1033819/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (2119947/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (102171/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (5736073/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (6518893/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (446651/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (39701/500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (241537/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (241537/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (1082781/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (168861/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (168861/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (36251/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (36251/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (36251/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (36251/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (130007/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (130007/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (60933/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (60933/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (39601/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (430399/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (1501/156250))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (144127/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1379 P domain) (by norm_num : (0 : ℝ) ≤ (8271/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (138759/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (90969/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (113559/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1650 P domain) (by norm_num : (0 : ℝ) ≤ (161799/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (100217/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (196623/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (413623/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (155361/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (312461/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (316573/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (220361/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (221963/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (6513/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2050 P domain) (by norm_num : (0 : ℝ) ≤ (212301/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2157 P domain) (by norm_num : (0 : ℝ) ≤ (113903/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (107431/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2175 P domain) (by norm_num : (0 : ℝ) ≤ (223279/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (487007/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (331151/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (398239/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (62719/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (302057016032034803004451277/3370230761123209860364924800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (462751882241455222590558216857/5055346141684814790547387200000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (840844471676954036661768781259/10110692283369629581094774400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (27107410787379657692690609419/120365384325828923584461600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (2105026105805924103367487986663/2022138456673925916218954880000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (202056391137866999202893220793/1011069228336962958109477440000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (46782737870769475567739552453/224682050741547324024328320000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (59734105598988244878751159/288876922381989416602707840000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (435070597754108995855127643491/2022138456673925916218954880000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (16179821783908259716800614881/67404615222464197207298496000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (38640500929110697939068305917/155549112051840455093765760000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (104244491288479289389277500661/505534614168481479054738720000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (28927321581007229284065302209/134809230444928394414596992000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (5016206623873650545138742103/28887692238198941660270784000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (368066322232346819863581477701/2022138456673925916218954880000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/20000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (39/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (61/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (392191/25000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (20761417/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (13666359/500000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (395727/40000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (5550977/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (7131271/200000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (51568811/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (964033/40000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (8981263/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (18812741/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (8333271/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (19722879/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (13878679/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (7774457/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (12709639/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (23537431/500000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (4046701/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (35279343/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (8783697/250000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (349487/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (53473537/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (2526117/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (13296593/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (17076799/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

theorem bound14 : (41699/100000) ≤ theta P Finset.univ 7 := by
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
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (3356139/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (1716911/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (1415347/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (11592767/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (5494819/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (10302703/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (10001139/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row149 P domain) (by norm_num : (0 : ℝ) ≤ (536513/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (1529223/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (20054231/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (4856007/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (188209/100000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (18119359/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (17516231/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (4836323/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (1561967/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (1561967/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row794 P domain) (by norm_num : (0 : ℝ) ≤ (235361/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (1120669/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (26651/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (26651/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (36617/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (36617/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (43439/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (43439/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (43439/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (43439/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (30287/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (6811/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (30287/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (6811/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (1341291/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (43247/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (26673/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (30227/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (17503/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1590 P domain) (by norm_num : (0 : ℝ) ≤ (1881/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1635 P domain) (by norm_num : (0 : ℝ) ≤ (1637/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (78679/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (404323/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (939229/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (304571/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (64503/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (9863/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (12491/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (91907/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (35107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row1932 P domain) (by norm_num : (0 : ℝ) ≤ (28009/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2034 P domain) (by norm_num : (0 : ℝ) ≤ (66013/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (66493/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (44343/5000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (89853/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (433979/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2299 P domain) (by norm_num : (0 : ℝ) ≤ (30217/250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (122989/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (3259822974668405388855832225267/15166038425054444371642161600000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1479519199313250904703429782067/7583019212527222185821080800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (4174857665090042667122103063001/15166038425054444371642161600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (968518272262034771918282600467/3791509606263611092910540400000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (7114982657462100898386550753813/5055346141684814790547387200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (147195572934424464466361440591/2527673070842407395273693600000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (133910983206501188210282529719/561705126853868310060820800000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (37339094812834368994947757/126383653542120369763684680000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1898836881334555045702991446289/5055346141684814790547387200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (126615201405891186551276880037/842557690280802465091231200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (151116494554314645652158606067/5055346141684814790547387200000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (27058246337593666108348002167/180548076488743385376692400000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (77526932418253529129255015131/337023076112320986036492480000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (10516040607918661832664657179/34625658504690512264023200000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1940615017577304913474121114423/5055346141684814790547387200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/20000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (229/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (67/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (193/400000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (167/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (251/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (48463467/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (37863411/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (5789271/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (6206811/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (1551141/100000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (20063111/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (4225847/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (11585697/200000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (33420769/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (17850511/500000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (20698739/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (10024891/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (18844899/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (6480651/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (3911113/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (34159687/500000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (1019317/40000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (14796703/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (653517/125000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (75529/12500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (11832687/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (25234007/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (2102193/200000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (524009/31250000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

theorem bound15 : theta P Finset.univ 7 ≤ (10841/25000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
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
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (6040447/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (1660483/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (2262143/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (5628703/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2371813/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (2389831/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (2991491/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (909929/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (132543/312500)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (1201033/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (1026253/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row201 P domain) (by norm_num : (0 : ℝ) ≤ (65039/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (5858199/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (6459859/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (83707/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (494747/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (494747/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (340141/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (201549/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (5327/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (5327/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (5327/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (5327/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (31209/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (31209/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (31209/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (31209/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (72687/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (72687/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (674193/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (44531/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (23041/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (101887/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1379 P domain) (by norm_num : (0 : ℝ) ≤ (13951/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1401 P domain) (by norm_num : (0 : ℝ) ≤ (235047/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (5177/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (204557/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1650 P domain) (by norm_num : (0 : ℝ) ≤ (292369/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (587769/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (68399/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (183103/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (1849/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (71457/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1802 P domain) (by norm_num : (0 : ℝ) ≤ (12741/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1912 P domain) (by norm_num : (0 : ℝ) ≤ (22707/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (2859/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (11857/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (19109/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (134501/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (136271/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (55287/2500000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (3189/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (775097/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (7607/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (98031094481564784402866705903/842557690280802465091231200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (10776115932676529953197272807/421278845140401232545615600000000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (391055177029621092253940071/11234102537077366201216416000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (13720457158975397450497111963/30091346081457230896115400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1108222640588177196537307452037/842557690280802465091231200000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (73561598422242921143767381721/421278845140401232545615600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1121338638544033615731152431/13373931591758769287162400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (5407184805039852050164731359/52659855642550154068201950000000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (18858372658501230963057332291/168511538056160493018246240000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (15970085382299016141860599261/140426281713467077515205200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (103597418705662618863814555277/842557690280802465091231200000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (2121559397694977985425291119/16203032505400047405600600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (539260251561677521711260721/3847295389410056918224800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (567132325279973775084510809/3370230761123209860364924800000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (21365712533123137969111237423/120365384325828923584461600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (187/500000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (61/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/20000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (103/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (239/1000000000)))
      (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (31727239/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (2046443/100000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (9352031/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (69427149/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (6664031/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (45506149/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (4625399/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (824117/62500000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (34429053/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (19490619/500000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (12844421/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (31229423/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (6930317/200000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (41093303/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (13828929/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (7697169/125000000000000)))
      (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (54551921/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (20454167/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (1596951/250000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (12038747/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (271359/25000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (7162609/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (616651/200000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (67921529/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038
