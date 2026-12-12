module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound22 : (171/250) ≤ theta P Finset.univ 11 := by
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (2262931/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (3935499/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (907591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row73 P domain) (by norm_num : (0 : ℝ) ≤ (2231703/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (2731681/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (2419181/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row121 P domain) (by norm_num : (0 : ℝ) ≤ (2106681/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (387931/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row139 P domain) (by norm_num : (0 : ℝ) ≤ (1018319/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row155 P domain) (by norm_num : (0 : ℝ) ≤ (1481681/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1169181/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row181 P domain) (by norm_num : (0 : ℝ) ≤ (44509/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (1135729/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row197 P domain) (by norm_num : (0 : ℝ) ≤ (5544181/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row213 P domain) (by norm_num : (0 : ℝ) ≤ (5231681/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row227 P domain) (by norm_num : (0 : ℝ) ≤ (5277863/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row259 P domain) (by norm_num : (0 : ℝ) ≤ (1872831/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (814837/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row421 P domain) (by norm_num : (0 : ℝ) ≤ (376193/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row426 P domain) (by norm_num : (0 : ℝ) ≤ (316349/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row428 P domain) (by norm_num : (0 : ℝ) ≤ (7697/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (4606681/5000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (9/250000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound23 : theta P Finset.univ 11 ≤ (14169/20000) := by
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo6 : -P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).1]
  have lo8 : -P.X 4 ≤ (1/12) := by linarith only [(P.half_box 4).1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (5737747/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (3004697/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (4254697/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (71388/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row101 P domain) (by norm_num : (0 : ℝ) ≤ (1763283/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2709533/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (649229/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row133 P domain) (by norm_num : (0 : ℝ) ≤ (496137/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (426599/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row149 P domain) (by norm_num : (0 : ℝ) ≤ (363677/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (1049953/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (881567/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (180479/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row203 P domain) (by norm_num : (0 : ℝ) ≤ (439083/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row219 P domain) (by norm_num : (0 : ℝ) ≤ (64651/156250)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (3007967/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (1754697/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row347 P domain) (by norm_num : (0 : ℝ) ≤ (327/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row420 P domain) (by norm_num : (0 : ℝ) ≤ (977151/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row421 P domain) (by norm_num : (0 : ℝ) ≤ (753131/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row423 P domain) (by norm_num : (0 : ℝ) ≤ (12088/78125)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (336729/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (13/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (51/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (21/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/15625000)))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P]

theorem bound26 : (20467/25000) ≤ theta P Finset.univ 13 := by
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (2260231/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (441069/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (3711531/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (6830357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (6205357/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (3/32))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row121 P domain) (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (4955357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row153 P domain) (by norm_num : (0 : ℝ) ≤ (4330357/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (892857/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row171 P domain) (by norm_num : (0 : ℝ) ≤ (1919643/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row187 P domain) (by norm_num : (0 : ℝ) ≤ (3080357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (2455357/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (11830357/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row227 P domain) (by norm_num : (0 : ℝ) ≤ (2809413/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row259 P domain) (by norm_num : (0 : ℝ) ≤ (5586531/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row273 P domain) (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row418 P domain) (by norm_num : (0 : ℝ) ≤ (603533/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row421 P domain) (by norm_num : (0 : ℝ) ≤ (3119301/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row425 P domain) (by norm_num : (0 : ℝ) ≤ (19377/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row426 P domain) (by norm_num : (0 : ℝ) ≤ (323/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (10580357/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/200000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P]

theorem bound27 : theta P Finset.univ 13 ≤ (41971/50000) := by
  have lo7 : -P.Y 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.2.1]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (17/32)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row43 P domain) (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (161021/500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row73 P domain) (by norm_num : (0 : ℝ) ≤ (151479/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (1447519/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (1572519/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row117 P domain) (by norm_num : (0 : ℝ) ≤ (11409/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (8476187/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (1822519/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row149 P domain) (by norm_num : (0 : ℝ) ≤ (3538313/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (2660969/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row165 P domain) (by norm_num : (0 : ℝ) ≤ (394281/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (7208347/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row181 P domain) (by norm_num : (0 : ℝ) ≤ (2197519/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (9214831/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (599441/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row217 P domain) (by norm_num : (0 : ℝ) ≤ (447519/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (447519/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row349 P domain) (by norm_num : (0 : ℝ) ≤ (72519/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row423 P domain) (by norm_num : (0 : ℝ) ≤ (5/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (697519/2000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/125000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (39/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (11/200000000))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008
