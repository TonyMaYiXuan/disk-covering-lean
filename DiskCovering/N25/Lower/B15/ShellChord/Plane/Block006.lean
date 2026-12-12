module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound8 : (2121/10000) ≤ theta P Finset.univ 4 := by
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (5465909/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row47 P domain) (by norm_num : (0 : ℝ) ≤ (2001263/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row69 P domain) (by norm_num : (0 : ℝ) ≤ (12471591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (8724061/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (312253/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row101 P domain) (by norm_num : (0 : ℝ) ≤ (11221591/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row117 P domain) (by norm_num : (0 : ℝ) ≤ (727211/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (7687747/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row133 P domain) (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (1453187/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (9346591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (8721591/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (8096591/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (1414367/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (6846591/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row231 P domain) (by norm_num : (0 : ℝ) ≤ (56177/156250)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row247 P domain) (by norm_num : (0 : ℝ) ≤ (484533/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (2626263/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row423 P domain) (by norm_num : (0 : ℝ) ≤ (215041/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (5596591/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (567391/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (17/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (39/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/80000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P]

theorem bound9 : theta P Finset.univ 4 ≤ (24269/100000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (21/32)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row19 P domain) (by norm_num : (0 : ℝ) ≤ (820833/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (209003/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (2119643/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row55 P domain) (by norm_num : (0 : ℝ) ≤ (291/400))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row89 P domain) (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (5/8))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row121 P domain) (by norm_num : (0 : ℝ) ≤ (11/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (3/4))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (982143/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (2455357/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (1919643/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row197 P domain) (by norm_num : (0 : ℝ) ≤ (611413/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (4388587/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (17/16))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row227 P domain) (by norm_num : (0 : ℝ) ≤ (409/800)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row259 P domain) (by norm_num : (0 : ℝ) ≤ (491/800)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row347 P domain) (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row420 P domain) (by norm_num : (0 : ℝ) ≤ (59/640))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row434 P domain) (by norm_num : (0 : ℝ) ≤ (30599/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (19/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P]

theorem bound10 : (28161/100000) ≤ theta P Finset.univ 5 := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have lo12 : -P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (4253417/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row47 P domain) (by norm_num : (0 : ℝ) ≤ (1653749/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (1071127/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row73 P domain) (by norm_num : (0 : ℝ) ≤ (309279/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (2766171/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row101 P domain) (by norm_num : (0 : ℝ) ≤ (2609921/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row117 P domain) (by norm_num : (0 : ℝ) ≤ (2453671/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row133 P domain) (by norm_num : (0 : ℝ) ≤ (2297421/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row149 P domain) (by norm_num : (0 : ℝ) ≤ (3999467/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1984921/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row181 P domain) (by norm_num : (0 : ℝ) ≤ (3061967/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (4763/40000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (6071127/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (309279/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (1516171/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (751097/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row231 P domain) (by norm_num : (0 : ℝ) ≤ (829371/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row245 P domain) (by norm_num : (0 : ℝ) ≤ (882187/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (2278749/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row423 P domain) (by norm_num : (0 : ℝ) ≤ (80371/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (1203671/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (23/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (47/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (23/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (101/1000000000)))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

theorem bound11 : theta P Finset.univ 5 ≤ (1937/6250) := by
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (3084239/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row19 P domain) (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (99077/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row55 P domain) (by norm_num : (0 : ℝ) ≤ (558241/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row69 P domain) (by norm_num : (0 : ℝ) ≤ (566267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (4791697/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1990489/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row107 P domain) (by norm_num : (0 : ℝ) ≤ (2302989/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row121 P domain) (by norm_num : (0 : ℝ) ≤ (4836957/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row123 P domain) (by norm_num : (0 : ℝ) ≤ (197011/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (2927989/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (3240489/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (3552989/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (588121/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (165773/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (1525621/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (4490489/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row227 P domain) (by norm_num : (0 : ℝ) ≤ (90301/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row259 P domain) (by norm_num : (0 : ℝ) ≤ (318183/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row347 P domain) (by norm_num : (0 : ℝ) ≤ (52801/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row420 P domain) (by norm_num : (0 : ℝ) ≤ (5/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (5115489/5000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006
