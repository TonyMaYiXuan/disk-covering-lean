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

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem bound0 : (1813/100000) ≤ theta P Finset.univ 0 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have lo11 : -P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have hi24 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have lo33 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi39 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have hi55 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo58 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo67 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have lo73 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (4890201/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row23 P domain) (by norm_num : (0 : ℝ) ≤ (1951613/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (649349/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (3243653/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (1231813/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (2308071/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (5441937/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (4981471/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (465323/500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (1159521/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row185 P domain) (by norm_num : (0 : ℝ) ≤ (6257279/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (6353989/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row201 P domain) (by norm_num : (0 : ℝ) ≤ (31317/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row217 P domain) (by norm_num : (0 : ℝ) ≤ (702621/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row231 P domain) (by norm_num : (0 : ℝ) ≤ (99527/156250)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row404 P domain) (by norm_num : (0 : ℝ) ≤ (1216069/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (218859/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (218859/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (234923/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (212647/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (212647/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (1693/125000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (20591/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (1693/125000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (20591/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (118177/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (118177/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (118177/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (118177/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (252143/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (252143/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (1025769/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1348 P domain) (by norm_num : (0 : ℝ) ≤ (151969/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1401 P domain) (by norm_num : (0 : ℝ) ≤ (154603/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1584 P domain) (by norm_num : (0 : ℝ) ≤ (296/15625)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (2389/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1629 P domain) (by norm_num : (0 : ℝ) ≤ (13177/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (479/15625)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (35261/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (165819/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (277837/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (20683/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (105647/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (67223/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1802 P domain) (by norm_num : (0 : ℝ) ≤ (174389/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (11739/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1924 P domain) (by norm_num : (0 : ℝ) ≤ (7653/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (22449/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (180897/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (53427/2500000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (5413/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (856693/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2300 P domain) (by norm_num : (0 : ℝ) ≤ (643107/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (400077/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1568693045542877228727471180923/3791509606263611092910540400000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1093090490808800663685133913/270822114733115078065038600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (133544543307049160757041770453/1263836535421203697636846800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (23307442184358382100693767/1516603842505444437164216160000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (948415311399441656343523752703/541644229466230156130077200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (28758276444198836732490543613/236969350391475693306908775000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (47038498549007978383131727963/421278845140401232545615600000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (15209071802294486300340255271/145827292548600426650405400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (585743712366115650110587117/108328845893246031226015440000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1699807116420773580438136271/45137019122185846344173100000000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (105997861613235398485140300623/3791509606263611092910540400000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (77620862614011816928798663279/1895754803131805546455270200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (64009220464711072043086824233/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1230603509071227652845514873/13541105736655753903251930000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (381354918706053325068407310581/3791509606263611092910540400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (91/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/1600000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (213/250000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (27/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/25000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (47/200000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (97/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (17/50000000)))
      (mul_le_mul_of_nonneg_left hi24 (by norm_num : (0 : ℝ) ≤ (10438067/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (8791069/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (3824497/100000000000000)))
      (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (4346771/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (34013653/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (8064387/125000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (21851839/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi39 (by norm_num : (0 : ℝ) ≤ (49692009/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (11277111/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (9721167/125000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (19731963/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (48054171/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (2253249/50000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (4768601/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (1111687/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi55 (by norm_num : (0 : ℝ) ≤ (6975869/500000000000000)))
      (mul_le_mul_of_nonneg_left lo58 (by norm_num : (0 : ℝ) ≤ (71358029/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (18031/1562500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (5386249/125000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (21941963/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo67 (by norm_num : (0 : ℝ) ≤ (31101/4000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (17366397/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (194553/5000000000000)))
      (mul_le_mul_of_nonneg_left lo73 (by norm_num : (0 : ℝ) ≤ (4126517/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P]

theorem bound1 : theta P Finset.univ 0 ≤ (4097/100000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have lo5 : -P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have lo9 : -P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.1]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo35 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have lo54 : -(point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).1]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have hi62 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have hi63 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (11427691/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row29 P domain) (by norm_num : (0 : ℝ) ≤ (11604/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (133197/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (7014473/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2539727/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (9595331/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (24513/16000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (11168799/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (2398833/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (1038269/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (539317/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (1118999/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (18549823/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row213 P domain) (by norm_num : (0 : ℝ) ≤ (1460159/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (11894867/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (9920751/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row245 P domain) (by norm_num : (0 : ℝ) ≤ (2145393/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (1039053/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (22163/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (22163/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (463603/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (233373/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (113771/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1358 P domain) (by norm_num : (0 : ℝ) ≤ (17489/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (76247/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (43903/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1597 P domain) (by norm_num : (0 : ℝ) ≤ (89791/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (164963/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1637 P domain) (by norm_num : (0 : ℝ) ≤ (927/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (376383/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (523701/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (846959/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1690 P domain) (by norm_num : (0 : ℝ) ≤ (25019/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (1001/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (413313/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2294 P domain) (by norm_num : (0 : ℝ) ≤ (12197/625000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2299 P domain) (by norm_num : (0 : ℝ) ≤ (747557/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (73279404424207463753/646432978883403168000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (14877160088544838186259/101813194174135998960000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (36425627960554001662841/203626388348271997920000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (5288297881570460562097/16968865695689333160000000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (451432620815088494116261/1018131941741359989600000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (7253044216673640759631/20362638834827199792000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (5055166172049431390443/22625154260919110880000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (2426574235311284826479/12726649271766999870000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (32153879981516231933341/203626388348271997920000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (853322227204117808503/33937731391378666320000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (310274884047923687861/40725277669654399584000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (293667221560855133201/7272371012438285640000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (11752209607331822937317/67875462782757332640000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (31145287720143496947137/101813194174135998960000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (68961883223751319184597/203626388348271997920000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (39/50000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (189/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (131/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (1615687/125000000000000)))
      (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (14630417/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (83139781/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (6806713/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (60302881/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo35 (by norm_num : (0 : ℝ) ≤ (25152139/500000000000000)))
      (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (16662269/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (5330137/250000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (5008917/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (66647637/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi63 (by norm_num : (0 : ℝ) ≤ (15625947/200000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (70670161/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P]

theorem bound2 : (4629/100000) ≤ theta P Finset.univ 1 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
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
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have lo25 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have lo32 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have hi34 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have hi38 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have lo42 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have hi43 : (point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).2]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have lo47 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have lo51 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have hi69 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo71 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (18571893/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row27 P domain) (by norm_num : (0 : ℝ) ≤ (50123/50000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row41 P domain) (by norm_num : (0 : ℝ) ≤ (4550881/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (19622121/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (18699283/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (870673/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (6583723/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (415397/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (7440953/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1732909/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row169 P domain) (by norm_num : (0 : ℝ) ≤ (23949/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (12783383/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (2372109/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (5072841/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (9222843/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (2053073/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (110069/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (110069/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (2461/40000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row796 P domain) (by norm_num : (0 : ℝ) ≤ (41359/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row804 P domain) (by norm_num : (0 : ℝ) ≤ (569687/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row852 P domain) (by norm_num : (0 : ℝ) ≤ (569687/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row907 P domain) (by norm_num : (0 : ℝ) ≤ (121549/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row955 P domain) (by norm_num : (0 : ℝ) ≤ (121549/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (677851/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (677851/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1112 P domain) (by norm_num : (0 : ℝ) ≤ (144627/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1160 P domain) (by norm_num : (0 : ℝ) ≤ (144627/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1215 P domain) (by norm_num : (0 : ℝ) ≤ (880433/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1263 P domain) (by norm_num : (0 : ℝ) ≤ (880433/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1319 P domain) (by norm_num : (0 : ℝ) ≤ (125731/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1320 P domain) (by norm_num : (0 : ℝ) ≤ (1480131/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1358 P domain) (by norm_num : (0 : ℝ) ≤ (315813/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1385 P domain) (by norm_num : (0 : ℝ) ≤ (17109/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (407589/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1591 P domain) (by norm_num : (0 : ℝ) ≤ (857/50000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1631 P domain) (by norm_num : (0 : ℝ) ≤ (584209/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1650 P domain) (by norm_num : (0 : ℝ) ≤ (384351/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1663 P domain) (by norm_num : (0 : ℝ) ≤ (57763/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (127531/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (500027/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (1355833/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1788 P domain) (by norm_num : (0 : ℝ) ≤ (103009/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (155659/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1802 P domain) (by norm_num : (0 : ℝ) ≤ (260941/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (243571/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1924 P domain) (by norm_num : (0 : ℝ) ≤ (248111/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (61649/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2049 P domain) (by norm_num : (0 : ℝ) ≤ (62097/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2158 P domain) (by norm_num : (0 : ℝ) ≤ (356871/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2174 P domain) (by norm_num : (0 : ℝ) ≤ (144627/2000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (339253/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2299 P domain) (by norm_num : (0 : ℝ) ≤ (574503/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2305 P domain) (by norm_num : (0 : ℝ) ≤ (675763/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (4695541356166209605687345357/96292307460663138867569280000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (35102878202283359397380586877/722192305954973541506769600000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (66406171960631873373478607863/1444384611909947083013539200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (18855861238774365720875983169/120365384325828923584461600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (22780010628332820732981335831/10110692283369629581094774400000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (78058080662039069520908627971/144438461190994708301353920000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (86309024686272872198644857091/160487179101105231445948800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (654584946816294674632921606357/1263836535421203697636846800000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (5210082483422813479114394889619/10110692283369629581094774400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (830706849239880580368454343317/1685115380561604930182462400000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (76271446220488300988642278441/155549112051840455093765760000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1384872950341918669404152820757/2527673070842407395273693600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1837631570086710253222544440597/3370230761123209860364924800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (2127646049398126759406979009877/5055346141684814790547387200000000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (5239764236025672558974457498517/10110692283369629581094774400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (7/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/2500000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (559/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (61/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/1562500)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (63/80000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (111/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (903/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (1499927/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo25 (by norm_num : (0 : ℝ) ≤ (6814483/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (252669/15625000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (15379029/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (9513689/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (8811193/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (820089/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (53206583/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (30216113/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi43 (by norm_num : (0 : ℝ) ≤ (25432589/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (25568961/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo47 (by norm_num : (0 : ℝ) ≤ (37740867/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (10274369/500000000000000)))
      (mul_le_mul_of_nonneg_left lo51 (by norm_num : (0 : ℝ) ≤ (169667/5000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (1365899/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (3624723/100000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (78718071/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (1468793/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (87176499/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (23188147/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (95113/50000000000000)))
      (mul_le_mul_of_nonneg_left hi69 (by norm_num : (0 : ℝ) ≤ (3047597/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo71 (by norm_num : (0 : ℝ) ≤ (653313/40000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (9094219/1000000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P]

theorem bound3 : theta P Finset.univ 1 ≤ (4017/50000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have hi5 : P.Y 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi7 : P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.1]
  have hi9 : P.Y 4 ≤ (1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.2.2]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have lo24 : -(point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).1]
  have hi25 : (point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).2]
  have hi32 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi33 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have lo34 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi35 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo38 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have lo39 : -(point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).1]
  have hi42 : (point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).2]
  have lo43 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have hi46 : (point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).2]
  have hi47 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have lo50 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have hi51 : (point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).2]
  have hi54 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo55 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have hi58 : radiusAt P 0 ≤ 5 := by linarith only [(radiusAt_bounds P 0).2]
  have lo62 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have lo63 : -radiusAt P 5 ≤ 0 := by linarith only [(radiusAt_bounds P 5).1]
  have hi65 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have hi67 : radiusAt P 9 ≤ 5 := by linarith only [(radiusAt_bounds P 9).2]
  have lo69 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have hi71 : radiusAt P 13 ≤ 5 := by linarith only [(radiusAt_bounds P 13).2]
  have hi73 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row0 P domain) (by norm_num : (0 : ℝ) ≤ (17839899/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block021.row43 P domain) (by norm_num : (0 : ℝ) ≤ (38591/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row85 P domain) (by norm_num : (0 : ℝ) ≤ (3273093/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row87 P domain) (by norm_num : (0 : ℝ) ≤ (2036703/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row103 P domain) (by norm_num : (0 : ℝ) ≤ (13816719/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row105 P domain) (by norm_num : (0 : ℝ) ≤ (535727/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row119 P domain) (by norm_num : (0 : ℝ) ≤ (4045979/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block022.row135 P domain) (by norm_num : (0 : ℝ) ≤ (590147/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row137 P domain) (by norm_num : (0 : ℝ) ≤ (529253/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row151 P domain) (by norm_num : (0 : ℝ) ≤ (5466057/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1414753/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row183 P domain) (by norm_num : (0 : ℝ) ≤ (23653881/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block023.row199 P domain) (by norm_num : (0 : ℝ) ≤ (12212851/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row215 P domain) (by norm_num : (0 : ℝ) ≤ (25327719/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block024.row229 P domain) (by norm_num : (0 : ℝ) ≤ (26099539/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block025.row414 P domain) (by norm_num : (0 : ℝ) ≤ (8857421/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row433 P domain) (by norm_num : (0 : ℝ) ≤ (2257199/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row553 P domain) (by norm_num : (0 : ℝ) ≤ (2257199/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row794 P domain) (by norm_num : (0 : ℝ) ≤ (1243/80000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row795 P domain) (by norm_num : (0 : ℝ) ≤ (358531/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row803 P domain) (by norm_num : (0 : ℝ) ≤ (78949/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row851 P domain) (by norm_num : (0 : ℝ) ≤ (78949/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row906 P domain) (by norm_num : (0 : ℝ) ≤ (16211/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row954 P domain) (by norm_num : (0 : ℝ) ≤ (16211/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1009 P domain) (by norm_num : (0 : ℝ) ≤ (121567/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1057 P domain) (by norm_num : (0 : ℝ) ≤ (121567/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block030.row1111 P domain) (by norm_num : (0 : ℝ) ≤ (54497/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1159 P domain) (by norm_num : (0 : ℝ) ≤ (54497/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1214 P domain) (by norm_num : (0 : ℝ) ≤ (204337/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1262 P domain) (by norm_num : (0 : ℝ) ≤ (204337/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1318 P domain) (by norm_num : (0 : ℝ) ≤ (1853927/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1354 P domain) (by norm_num : (0 : ℝ) ≤ (95101/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block031.row1360 P domain) (by norm_num : (0 : ℝ) ≤ (183651/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1386 P domain) (by norm_num : (0 : ℝ) ≤ (55359/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1400 P domain) (by norm_num : (0 : ℝ) ≤ (111783/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1590 P domain) (by norm_num : (0 : ℝ) ≤ (26971/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1635 P domain) (by norm_num : (0 : ℝ) ≤ (477141/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032.row1636 P domain) (by norm_num : (0 : ℝ) ≤ (16031/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1651 P domain) (by norm_num : (0 : ℝ) ≤ (610389/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1664 P domain) (by norm_num : (0 : ℝ) ≤ (1335009/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1679 P domain) (by norm_num : (0 : ℝ) ≤ (415451/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1685 P domain) (by norm_num : (0 : ℝ) ≤ (299007/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1789 P domain) (by norm_num : (0 : ℝ) ≤ (256007/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1803 P domain) (by norm_num : (0 : ℝ) ≤ (16211/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1911 P domain) (by norm_num : (0 : ℝ) ≤ (55281/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033.row1925 P domain) (by norm_num : (0 : ℝ) ≤ (222731/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2035 P domain) (by norm_num : (0 : ℝ) ≤ (174729/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2050 P domain) (by norm_num : (0 : ℝ) ≤ (88993/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2157 P domain) (by norm_num : (0 : ℝ) ≤ (4639/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2175 P domain) (by norm_num : (0 : ℝ) ≤ (18719/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2279 P domain) (by norm_num : (0 : ℝ) ≤ (116219/10000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2280 P domain) (by norm_num : (0 : ℝ) ≤ (463953/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034.row2296 P domain) (by norm_num : (0 : ℝ) ≤ (69513/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035.row2299 P domain) (by norm_num : (0 : ℝ) ≤ (1631427/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (294852201135291697285936459871/674046152224641972072984960000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (77404482324805078346640810641/5055346141684814790547387200000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (68888174382303313464573895501/10110692283369629581094774400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (24382109451184731968535784357/842557690280802465091231200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1377692476558246264706864400017/2022138456673925916218954880000000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1266150077163668549321676135317/5055346141684814790547387200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (27697270873369644614154449959/160487179101105231445948800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (7343334604951637265611307851/36109615297748677075338480000000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1268761600081408946419544275063/10110692283369629581094774400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (24675394132335433468959290023/240730768651657847168923200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1260063692590001675854145697749/10110692283369629581094774400000000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (194640763858632008147030202193/2527673070842407395273693600000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (45174532669340796735903151/51849704017280151697921920000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (160253461730952478495348584431/5055346141684814790547387200000000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (96809784429991486832841652079/10110692283369629581094774400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (19/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (7/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (17/80000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (49/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (61/100000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (323/400000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (113/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1019/1000000000)))
      (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (12709657/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi25 (by norm_num : (0 : ℝ) ≤ (38406907/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (42865763/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (10764727/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (11572747/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi35 (by norm_num : (0 : ℝ) ≤ (6854331/125000000000000)))
      (mul_le_mul_of_nonneg_left lo38 (by norm_num : (0 : ℝ) ≤ (1130077/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo39 (by norm_num : (0 : ℝ) ≤ (2695641/250000000000000)))
      (mul_le_mul_of_nonneg_left hi42 (by norm_num : (0 : ℝ) ≤ (44930953/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo43 (by norm_num : (0 : ℝ) ≤ (16088849/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (1653977/125000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi47 (by norm_num : (0 : ℝ) ≤ (8537/200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (12935337/250000000000000)))
      (mul_le_mul_of_nonneg_left hi51 (by norm_num : (0 : ℝ) ≤ (7340479/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (9804213/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo55 (by norm_num : (0 : ℝ) ≤ (6937343/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi58 (by norm_num : (0 : ℝ) ≤ (9388237/125000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo62 (by norm_num : (0 : ℝ) ≤ (52452729/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo63 (by norm_num : (0 : ℝ) ≤ (29859673/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi65 (by norm_num : (0 : ℝ) ≤ (59791/12500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi67 (by norm_num : (0 : ℝ) ≤ (639231/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo69 (by norm_num : (0 : ℝ) ≤ (793881/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi71 (by norm_num : (0 : ℝ) ≤ (7375073/100000000000000)))
      (mul_le_mul_of_nonneg_left hi73 (by norm_num : (0 : ℝ) ≤ (2092081/200000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036
