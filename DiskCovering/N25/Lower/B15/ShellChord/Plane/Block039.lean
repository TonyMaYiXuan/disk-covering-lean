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

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound18 : (2751/5000) ≤ theta P Finset.univ 9 := by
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
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (2122241/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (81531/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (2459223/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (577143/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (130357/200000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (189801/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (2884871/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row121 P domain) (by norm_num : (0 : ℝ) ≤ (5733979/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (5175673/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (14723591/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (2833057/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row181 P domain) (by norm_num : (0 : ℝ) ≤ (3527489/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (6817451/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (3320817/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (8022889/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (967967/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (6472/15625))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (1262261/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (1262261/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row794 P domain) (by norm_num : (0 : ℝ) ≤ (280093/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (6571/80000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (369883/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (369883/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (35597/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (35597/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (135491/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (15291/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (809/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (70723/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1590 P domain) (by norm_num : (0 : ℝ) ≤ (55533/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1635 P domain) (by norm_num : (0 : ℝ) ≤ (3211/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (49457/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (314043/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (84493/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (126179/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (278621/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (149927/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (258997/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (260879/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2034 P domain) (by norm_num : (0 : ℝ) ≤ (92819/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2050 P domain) (by norm_num : (0 : ℝ) ≤ (15261/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2060 P domain) (by norm_num : (0 : ℝ) ≤ (255323/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (7947/1250000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (6053/100000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2294 P domain) (by norm_num : (0 : ℝ) ≤ (50021/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (466587/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (9550297236690304054925572199/140426281713467077515205200000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (34766266645222223396976797419/270822114733115078065038600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (715597440675584045632359878359/3791509606263611092910540400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (79273971234479048562352133929/315959133855300924409211700000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (2896466362102694260044025171471/3791509606263611092910540400000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (39888106054563373142768041093/54164422946623015613007720000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (293542907870616436530821505667/421278845140401232545615600000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (347131593239773656464496735187/473938700782951386613817550000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (3005922453560662169790658595989/3791509606263611092910540400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (498605863477327927152830911867/631918267710601848818423400000000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (644100977701288096198334037139/758301921252722218582108080000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (612944337466121469936571788727/947877401565902773227635100000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (893549019168986265940323956467/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (180740414608790757614614467421/270822114733115078065038600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (2759235512165543524679287258387/3791509606263611092910540400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (31/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (23/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (193/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (39/50000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (107/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/250000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (11302501/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (15013523/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (18246987/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (31113771/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (21020899/500000000000000)))
      (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (20504761/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (1923539/50000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (22613283/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (12899641/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (649793/40000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (600607/250000000000000)))
      (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (57323941/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (172483/12500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (1083509/50000000000000)))
      (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (8847103/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (147409623/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (1714891/100000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (7339/1000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (24459379/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (6179373/250000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (7429543/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

theorem bound19 : theta P Finset.univ 9 ≤ (56747/100000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (7464651/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (1764873/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (1150773/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1682587/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (8949609/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row117 P domain) (by norm_num : (0 : ℝ) ≤ (3604923/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (2092297/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (307463/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (536673/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (94221/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row201 P domain) (by norm_num : (0 : ℝ) ≤ (369721/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row217 P domain) (by norm_num : (0 : ℝ) ≤ (80239/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (2141453/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (292851/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (941301/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (941301/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (57729/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (220967/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (38301/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (38301/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (5291/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (53497/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (5291/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (53497/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (175781/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (175781/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (456629/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (456629/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (124463/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (180923/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (175457/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1385 P domain) (by norm_num : (0 : ℝ) ≤ (6101/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1401 P domain) (by norm_num : (0 : ℝ) ≤ (50831/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (87679/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (71061/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1637 P domain) (by norm_num : (0 : ℝ) ≤ (131669/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (147459/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (255421/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (36371/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (2809/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (106217/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (6561/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1802 P domain) (by norm_num : (0 : ℝ) ≤ (264747/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (26669/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1924 P domain) (by norm_num : (0 : ℝ) ≤ (271661/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (741/62500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2036 P domain) (by norm_num : (0 : ℝ) ≤ (201177/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (322061/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (2892/78125)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (736053/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (21559/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (146563/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (21120966694196315178597530831/505534614168481479054738720000000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (27949931986998811247462875349/1263836535421203697636846800000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (3929193962807102071614467161/280852563426934155030410400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (4505069706418402847977971443/90274038244371692688346200000000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (411610163329572335266341120713/2527673070842407395273693600000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (116951921844017006721068716849/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1608869916512329223427200641/56170512685386831006082080000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (4110866123771907898403392921/315959133855300924409211700000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (58375680649086277952228811779/2527673070842407395273693600000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (13632020624272325177703799939/421278845140401232545615600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (9470485893627590073233155513/2527673070842407395273693600000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (304453792291045792797969527/9721819503240028443360360000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (80220894480217034838461827291/842557690280802465091231200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (183571828892712303457267447843/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (275881048146163065775078940539/2527673070842407395273693600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (67/200000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (389/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (21/50000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/20000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (487/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (5378923/100000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (2315033/100000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (15075169/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (1980461/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (50204849/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (21669931/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (1222461/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (17358657/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (10948543/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (2750881/125000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (12991369/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (2100277/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (26136493/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (11102449/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (44312793/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (8216971/250000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (3256567/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (5816001/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (15009429/250000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (61150251/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (655237/100000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (32666439/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (1206939/25000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (1834573/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P]

theorem bound22 : (68253/100000) ≤ theta P Finset.univ 11 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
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
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have hi50 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have lo65 : -radiusAt P 7 ≤ 0 := by linarith only [(radiusAt_bounds P 7).1]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (7464651/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row25 P domain) (by norm_num : (0 : ℝ) ≤ (1150773/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (1764873/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (2141453/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (80239/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row121 P domain) (by norm_num : (0 : ℝ) ≤ (369721/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (94221/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row153 P domain) (by norm_num : (0 : ℝ) ≤ (536673/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (307463/312500)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row197 P domain) (by norm_num : (0 : ℝ) ≤ (7209847/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (418459/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (8949609/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (1682587/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (3507159/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (941301/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (941301/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row794 P domain) (by norm_num : (0 : ℝ) ≤ (180923/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (124463/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (456629/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (456629/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (175781/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (175781/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (53497/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (5291/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (53497/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (5291/500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (38301/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (38301/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (220967/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (57729/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1354 P domain) (by norm_num : (0 : ℝ) ≤ (71061/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (131669/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (87679/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (147459/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1590 P domain) (by norm_num : (0 : ℝ) ≤ (6101/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (175457/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1650 P domain) (by norm_num : (0 : ℝ) ≤ (50831/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (736053/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (146563/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1684 P domain) (by norm_num : (0 : ℝ) ≤ (21559/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (2892/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (46881/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (741/62500)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1912 P domain) (by norm_num : (0 : ℝ) ≤ (201177/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (322061/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (26669/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2050 P domain) (by norm_num : (0 : ℝ) ≤ (271661/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2157 P domain) (by norm_num : (0 : ℝ) ≤ (6561/250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2175 P domain) (by norm_num : (0 : ℝ) ≤ (264747/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (255421/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (36371/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (98701/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (53691/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (4204977087929462661212789059/674046152224641972072984960000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (194532929639783824866457853203/5055346141684814790547387200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (24266121922697959817922027329/1444384611909947083013539200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (7841046170545107525712593083/280852563426934155030410400000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (5732395424096068112110021297247/10110692283369629581094774400000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (163142241269176910354770518203/1011069228336962958109477440000000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (243372347270024719111786119971/1123410253707736620121641600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (234788187779066958288752937701/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1426164986634026076658915959317/10110692283369629581094774400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (210921562209705882626106851051/1685115380561604930182462400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (52127373885619676120428885829/288876922381989416602707840000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (364416285649803738010437658871/2527673070842407395273693600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1684295857622622047555516069/16935832970468391258115200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (127809130613296800816775851533/722192305954973541506769600000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1337187312987645621783754379171/10110692283369629581094774400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/8000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (487/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (21/50000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (433/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (67/200000000)))
      (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (1980461/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (15075169/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (2315033/100000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (5378923/100000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (8216971/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (44312793/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (11102449/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (26136493/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (2100277/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (12991369/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (2750881/125000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (10948543/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi50 (by norm_num : (0 : ℝ) ≤ (17358657/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (1222461/125000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (35229807/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (22437111/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (5816001/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (3256567/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (1834573/500000000000000)))
      (mul_le_mul_of_nonneg_left lo65 (by norm_num : (0 : ℝ) ≤ (1206939/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (32666439/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (655237/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (61150251/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (15493029/200000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound23 : theta P Finset.univ 11 ≤ (3499/5000) := by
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
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo46 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (2122241/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (577143/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (81531/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (2459223/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (967967/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (8022889/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (3320817/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row133 P domain) (by norm_num : (0 : ℝ) ≤ (3527489/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (6817451/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (2833057/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (14723591/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (5175673/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (94901/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row201 P domain) (by norm_num : (0 : ℝ) ≤ (5544177/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row217 P domain) (by norm_num : (0 : ℝ) ≤ (744943/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row231 P domain) (by norm_num : (0 : ℝ) ≤ (130357/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (666401/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (1262261/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (1262261/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (135491/1250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (35597/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (35597/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (369883/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (369883/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (6571/80000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (280093/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1358 P domain) (by norm_num : (0 : ℝ) ≤ (3211/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1359 P domain) (by norm_num : (0 : ℝ) ≤ (49457/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1385 P domain) (by norm_num : (0 : ℝ) ≤ (55533/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (314043/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (809/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1637 P domain) (by norm_num : (0 : ℝ) ≤ (15291/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (70723/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (7947/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (6053/100000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1684 P domain) (by norm_num : (0 : ℝ) ≤ (466587/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1690 P domain) (by norm_num : (0 : ℝ) ≤ (50021/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1910 P domain) (by norm_num : (0 : ℝ) ≤ (92819/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1914 P domain) (by norm_num : (0 : ℝ) ≤ (255323/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1924 P domain) (by norm_num : (0 : ℝ) ≤ (15261/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (258997/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (260879/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (149927/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (1519/50000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (84493/1000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (129453/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (96309/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1975451206264235429253760101431/3791509606263611092910540400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (218843209032236407256096940839/1895754803131805546455270200000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (10609019106620209949678638159/50553461416848147905473872000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (288416611982139669484900460543/947877401565902773227635100000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1540644780608766901061611557299/3791509606263611092910540400000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (544735212133603304989328217667/1895754803131805546455270200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (81275601037240408696105828343/421278845140401232545615600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (18816033875737046396057562871/94787740156590277322763510000000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (56378762871062703446942647799/541644229466230156130077200000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (2361320939383158702591238127/8656414626172628066005800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (96609793788254368574465474197/541644229466230156130077200000000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (140358880481226293313978044603/947877401565902773227635100000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1043310292271088418165170247/19443639006480056886720720000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (159154792623506007127831320959/1895754803131805546455270200000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (5668632812147273922577334047/541644229466230156130077200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (31/10000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (107/2000000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (39/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (103/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (23/40000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (31113771/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (18246987/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (15013523/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (11302501/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (1083509/50000000000000)))
      (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (172483/12500000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (57323941/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (600607/250000000000000)))
      (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (649793/40000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (12899641/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (22613283/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (1923539/50000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (27960517/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (54389/125000000000000)))
      (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (147409623/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (8847103/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (7429543/500000000000000)))
      (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (6179373/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (24459379/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (7339/1000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (37782863/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039
