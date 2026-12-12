module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound30 : (47779/50000) ≤ theta P Finset.univ 15 := by
  have lo3 : -P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2 ≤ (1/12) := by linarith only [(P.half_box 2).2.1]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (8255461/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (3432949/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row69 P domain) (by norm_num : (0 : ℝ) ≤ (2807949/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (1527411/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (11588487/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (2637721/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (970007/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (5932949/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (4658027/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (6582871/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (5307949/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row169 P domain) (by norm_num : (0 : ℝ) ≤ (4995449/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (2032767/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (123483/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (4370449/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (988211/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row217 P domain) (by norm_num : (0 : ℝ) ≤ (7127687/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row259 P domain) (by norm_num : (0 : ℝ) ≤ (3745449/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row347 P domain) (by norm_num : (0 : ℝ) ≤ (467233/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row421 P domain) (by norm_num : (0 : ℝ) ≤ (709193/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row425 P domain) (by norm_num : (0 : ℝ) ≤ (115291/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (8432949/5000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P]

theorem bound31 : theta P Finset.univ 15 ≤ (97951/100000) := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi3 : P.Y 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi6 : P.X 3 ≤ (1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5 ≤ (1/12) := by linarith only [(P.half_box 5).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (189967/400000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (30027/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row45 P domain) (by norm_num : (0 : ℝ) ≤ (596939/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row47 P domain) (by norm_num : (0 : ℝ) ≤ (90899/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row63 P domain) (by norm_num : (0 : ℝ) ≤ (506077/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row71 P domain) (by norm_num : (0 : ℝ) ≤ (327131/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row73 P domain) (by norm_num : (0 : ℝ) ≤ (520849/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row89 P domain) (by norm_num : (0 : ℝ) ≤ (5118923/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (220213/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (6368923/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (6993923/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (7618923/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row165 P domain) (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (235741/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (8868923/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row197 P domain) (by norm_num : (0 : ℝ) ≤ (9493923/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row213 P domain) (by norm_num : (0 : ℝ) ≤ (144891/312500))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (548241/1000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (10743923/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row423 P domain) (by norm_num : (0 : ℝ) ≤ (1711153/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row437 P domain) (by norm_num : (0 : ℝ) ≤ (78547/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (1368923/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (33/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009
