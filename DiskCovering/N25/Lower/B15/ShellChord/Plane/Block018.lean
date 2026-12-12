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

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] (some 0))
include domain

theorem bound30 : (48117/50000) ≤ theta P Finset.univ 15 := by
  have hi0 : P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1 ≤ (1/12) := by linarith only [(P.half_box 1).2.1]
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
  have hi15 : P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have hi23 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi31 : (point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).2]
  have hi32 : (point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).2]
  have lo33 : -(point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).1]
  have hi34 : (point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).2]
  have lo37 : -(point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).1]
  have hi38 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo42 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have lo46 : -(point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).1]
  have lo49 : -(point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).1]
  have hi53 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have lo54 : -(point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).1]
  have lo57 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have lo61 : -radiusAt P 4 ≤ 0 := by linarith only [(radiusAt_bounds P 4).1]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have hi68 : radiusAt P 11 ≤ 5 := by linarith only [(radiusAt_bounds P 11).2]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have hi72 : radiusAt P 15 ≤ 5 := by linarith only [(radiusAt_bounds P 15).2]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (176951/156250)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row39 P domain) (by norm_num : (0 : ℝ) ≤ (566299/625000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row85 P domain) (by norm_num : (0 : ℝ) ≤ (14486811/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (13916013/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (6724119/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (1650637/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row137 P domain) (by norm_num : (0 : ℝ) ≤ (1568723/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (12302617/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (11731819/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (406391/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row185 P domain) (by norm_num : (0 : ℝ) ≤ (10882237/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row201 P domain) (by norm_num : (0 : ℝ) ≤ (1071783/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (872949/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row217 P domain) (by norm_num : (0 : ℝ) ≤ (1472891/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (4815791/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row275 P domain) (by norm_num : (0 : ℝ) ≤ (285399/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row421 P domain) (by norm_num : (0 : ℝ) ≤ (439507/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (11213783/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (861697/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row465 P domain) (by norm_num : (0 : ℝ) ≤ (127207/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (861697/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row585 P domain) (by norm_num : (0 : ℝ) ≤ (127207/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (419883/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (178673/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (178673/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (41871/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (41871/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (41871/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (41871/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1143 P domain) (by norm_num : (0 : ℝ) ≤ (75081/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1191 P domain) (by norm_num : (0 : ℝ) ≤ (75081/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1247 P domain) (by norm_num : (0 : ℝ) ≤ (75081/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1295 P domain) (by norm_num : (0 : ℝ) ≤ (75081/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (547381/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1410 P domain) (by norm_num : (0 : ℝ) ≤ (3771/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1432 P domain) (by norm_num : (0 : ℝ) ≤ (7669/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (42019/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1668 P domain) (by norm_num : (0 : ℝ) ≤ (66721/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (273421/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (54679/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (527183/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (436079/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (4749/312500))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (15343/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (63851/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (128187/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2072 P domain) (by norm_num : (0 : ℝ) ≤ (121177/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (122607/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2194 P domain) (by norm_num : (0 : ℝ) ≤ (74763/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (75081/5000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2316 P domain) (by norm_num : (0 : ℝ) ≤ (203877/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (626329/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (856499/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (56973/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (371022807484424662343834798490702605683/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (168072492841521298219534105920174607083/2365733668489681841774048664290929600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (301267163881660530534301625189995822649/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1048376807943287580493613955315646391783/1182866834244840920887024332145464800000000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1523452204482320667397264823524054863027/946293467395872736709619465716371840000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (438878988391847323942137026560896945969/2365733668489681841774048664290929600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (842880154982312581979507466471440500421/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (116889264055320545159857652331596576813/591433417122420460443512166072732400000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (900236290641182295374094632002419222987/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (501062711901810867466544476837834106199/2365733668489681841774048664290929600000000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (967247602002239669028322367025314820881/4731467336979363683548097328581859200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (306726645469344834251267469617864568957/1182866834244840920887024332145464800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1192028760075997271100303291821104884311/4731467336979363683548097328581859200000000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (463014780967890589433343029124037517277/2365733668489681841774048664290929600000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1364298473832335481316729204455907563037/4731467336979363683548097328581859200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (53/100000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (33/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (369/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (223/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (59/80000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (19/40000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (13/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (108097/15625000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (510463/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi31 (by norm_num : (0 : ℝ) ≤ (16952933/500000000000000)))
      (mul_le_mul_of_nonneg_left hi32 (by norm_num : (0 : ℝ) ≤ (830323/50000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo33 (by norm_num : (0 : ℝ) ≤ (68570947/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi34 (by norm_num : (0 : ℝ) ≤ (4469097/500000000000000)))
      (mul_le_mul_of_nonneg_left lo37 (by norm_num : (0 : ℝ) ≤ (93563/62500000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (1747677/50000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (27337059/1000000000000000)))
      (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (11445777/1000000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (4974021/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo46 (by norm_num : (0 : ℝ) ≤ (9753561/500000000000000)))
      (mul_le_mul_of_nonneg_left lo49 (by norm_num : (0 : ℝ) ≤ (75081/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi53 (by norm_num : (0 : ℝ) ≤ (1115649/25000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo54 (by norm_num : (0 : ℝ) ≤ (7396503/500000000000000)))
      (mul_le_mul_of_nonneg_left lo57 (by norm_num : (0 : ℝ) ≤ (7030431/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo61 (by norm_num : (0 : ℝ) ≤ (12017821/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (23034411/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (54883/3125000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (31758277/500000000000000)))
      (mul_le_mul_of_nonneg_left hi68 (by norm_num : (0 : ℝ) ≤ (10900571/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (21549/250000000000000)))
      (mul_le_mul_of_nonneg_left hi72 (by norm_num : (0 : ℝ) ≤ (10779/500000000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P]

theorem bound31 : theta P Finset.univ 15 ≤ (24321/25000) := by
  have lo0 : -P.X 0 ≤ (1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0 ≤ (1/12) := by linarith only [(P.half_box 0).2.2.1]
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
  have hi12 : P.X 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6 ≤ (1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.1]
  have lo15 : -P.Y 7 ≤ (1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have hi23 : (point P domain 0).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).1).2]
  have lo24 : -(point P domain 0).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 0).2).1]
  have hi29 : (point P domain 3).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).1).2]
  have hi30 : (point P domain 3).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 3).2).2]
  have lo31 : -(point P domain 4).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).1).1]
  have lo32 : -(point P domain 4).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 4).2).1]
  have hi33 : (point P domain 5).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).1).2]
  have lo34 : -(point P domain 5).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 5).2).1]
  have hi37 : (point P domain 7).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).1).2]
  have hi38 : (point P domain 7).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 7).2).2]
  have lo41 : -(point P domain 9).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).1).1]
  have lo42 : -(point P domain 9).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 9).2).1]
  have lo45 : -(point P domain 11).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).1).1]
  have hi46 : (point P domain 11).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 11).2).2]
  have hi49 : (point P domain 13).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).1).2]
  have lo50 : -(point P domain 13).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 13).2).1]
  have hi53 : (point P domain 15).1 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).1).2]
  have hi54 : (point P domain 15).2 ≤ 5 := by linarith only [(abs_le.mp (Z_box P (domain.1 0 (by decide)) 15).2).2]
  have lo57 : -radiusAt P 0 ≤ 0 := by linarith only [(radiusAt_bounds P 0).1]
  have hi60 : radiusAt P 3 ≤ 5 := by linarith only [(radiusAt_bounds P 3).2]
  have hi61 : radiusAt P 4 ≤ 5 := by linarith only [(radiusAt_bounds P 4).2]
  have hi62 : radiusAt P 5 ≤ 5 := by linarith only [(radiusAt_bounds P 5).2]
  have hi64 : radiusAt P 7 ≤ 5 := by linarith only [(radiusAt_bounds P 7).2]
  have lo66 : -radiusAt P 9 ≤ 0 := by linarith only [(radiusAt_bounds P 9).1]
  have lo68 : -radiusAt P 11 ≤ 0 := by linarith only [(radiusAt_bounds P 11).1]
  have lo70 : -radiusAt P 13 ≤ 0 := by linarith only [(radiusAt_bounds P 13).1]
  have lo72 : -radiusAt P 15 ≤ 0 := by linarith only [(radiusAt_bounds P 15).1]
  have z := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row0 P domain) (by norm_num : (0 : ℝ) ≤ (6645147/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row21 P domain) (by norm_num : (0 : ℝ) ≤ (626209/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block000.row41 P domain) (by norm_num : (0 : ℝ) ≤ (2864643/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row87 P domain) (by norm_num : (0 : ℝ) ≤ (2913823/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row103 P domain) (by norm_num : (0 : ℝ) ≤ (3213729/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row105 P domain) (by norm_num : (0 : ℝ) ≤ (292551/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row119 P domain) (by norm_num : (0 : ℝ) ≤ (15938569/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row135 P domain) (by norm_num : (0 : ℝ) ≤ (8282389/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block001.row151 P domain) (by norm_num : (0 : ℝ) ≤ (8593207/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row167 P domain) (by norm_num : (0 : ℝ) ≤ (17812623/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row183 P domain) (by norm_num : (0 : ℝ) ≤ (232611/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row199 P domain) (by norm_num : (0 : ℝ) ≤ (19235089/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row213 P domain) (by norm_num : (0 : ℝ) ≤ (1140369/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block002.row215 P domain) (by norm_num : (0 : ℝ) ≤ (14209767/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row229 P domain) (by norm_num : (0 : ℝ) ≤ (16060953/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row261 P domain) (by norm_num : (0 : ℝ) ≤ (2754973/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block003.row263 P domain) (by norm_num : (0 : ℝ) ≤ (215237/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block004.row446 P domain) (by norm_num : (0 : ℝ) ≤ (1119217/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row464 P domain) (by norm_num : (0 : ℝ) ≤ (554251/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row584 P domain) (by norm_num : (0 : ℝ) ≤ (554251/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row738 P domain) (by norm_num : (0 : ℝ) ≤ (190569/2500000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row828 P domain) (by norm_num : (0 : ℝ) ≤ (747459/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row836 P domain) (by norm_num : (0 : ℝ) ≤ (6343/312500)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row884 P domain) (by norm_num : (0 : ℝ) ≤ (6343/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row939 P domain) (by norm_num : (0 : ℝ) ≤ (38053/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row987 P domain) (by norm_num : (0 : ℝ) ≤ (38053/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1041 P domain) (by norm_num : (0 : ℝ) ≤ (38053/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1089 P domain) (by norm_num : (0 : ℝ) ≤ (38053/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block010.row1144 P domain) (by norm_num : (0 : ℝ) ≤ (3567/200000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1192 P domain) (by norm_num : (0 : ℝ) ≤ (3567/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1246 P domain) (by norm_num : (0 : ℝ) ≤ (3567/200000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1294 P domain) (by norm_num : (0 : ℝ) ≤ (3567/200000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1352 P domain) (by norm_num : (0 : ℝ) ≤ (805103/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1353 P domain) (by norm_num : (0 : ℝ) ≤ (111633/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1443 P domain) (by norm_num : (0 : ℝ) ≤ (87701/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1578 P domain) (by norm_num : (0 : ℝ) ≤ (81539/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1579 P domain) (by norm_num : (0 : ℝ) ≤ (81303/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011.row1582 P domain) (by norm_num : (0 : ℝ) ≤ (116983/2000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1589 P domain) (by norm_num : (0 : ℝ) ≤ (248681/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1627 P domain) (by norm_num : (0 : ℝ) ≤ (1961/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1687 P domain) (by norm_num : (0 : ℝ) ≤ (7889/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1701 P domain) (by norm_num : (0 : ℝ) ≤ (922703/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1717 P domain) (by norm_num : (0 : ℝ) ≤ (439447/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1727 P domain) (by norm_num : (0 : ℝ) ≤ (44569/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1825 P domain) (by norm_num : (0 : ℝ) ≤ (86319/5000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012.row1839 P domain) (by norm_num : (0 : ℝ) ≤ (174299/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1948 P domain) (by norm_num : (0 : ℝ) ≤ (9067/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row1962 P domain) (by norm_num : (0 : ℝ) ≤ (145623/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2071 P domain) (by norm_num : (0 : ℝ) ≤ (80739/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2086 P domain) (by norm_num : (0 : ℝ) ≤ (20423/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2193 P domain) (by norm_num : (0 : ℝ) ≤ (5437/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2212 P domain) (by norm_num : (0 : ℝ) ≤ (17063/1250000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013.row2317 P domain) (by norm_num : (0 : ℝ) ≤ (104301/1250000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2336 P domain) (by norm_num : (0 : ℝ) ≤ (717809/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2341 P domain) (by norm_num : (0 : ℝ) ≤ (330861/10000000)))
      (mul_le_mul_of_nonneg_left (DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014.row2345 P domain) (by norm_num : (0 : ℝ) ≤ (3487/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (4260939476579891271741333398886542422173/23245904742550786793084130353467395200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1527139492916020934479988966015083627253/11622952371275393396542065176733697600000000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (476971979170886213129790570172947433161/23245904742550786793084130353467395200000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (513472013241277589619539394821571747761/5811476185637696698271032588366848800000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (22088644929893164073428599083527414257297/23245904742550786793084130353467395200000000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (965387061752940715099500404773934229859/2324590474255078679308413035346739520000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1206744303825936821173378368697566732989/3320843534650112399012018621923913600000000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (868663627421607187459622289391924327347/2905738092818848349135516294183424400000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (5742648528625008096895622848279019451109/23245904742550786793084130353467395200000000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (256533465870493233231453437227061995077/2324590474255078679308413035346739520000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1358674167957082929533178905414244783103/23245904742550786793084130353467395200000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (186554650831012310521208972938970516307/5811476185637696698271032588366848800000000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (460441887423800160696519575100493102439/23245904742550786793084130353467395200000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1161343437084428597966166990493069516813/11622952371275393396542065176733697600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1204756890661627919405276412495774681293/23245904742550786793084130353467395200000000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (27/80000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/16000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (23/50000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (141/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (67/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (77/250000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (12982053/200000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo24 (by norm_num : (0 : ℝ) ≤ (45498631/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi29 (by norm_num : (0 : ℝ) ≤ (27518981/1000000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi30 (by norm_num : (0 : ℝ) ≤ (39463457/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo31 (by norm_num : (0 : ℝ) ≤ (631999/25000000000000)))
      (mul_le_mul_of_nonneg_left lo32 (by norm_num : (0 : ℝ) ≤ (250009/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi33 (by norm_num : (0 : ℝ) ≤ (4046387/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo34 (by norm_num : (0 : ℝ) ≤ (7067463/125000000000000)))
      (mul_le_mul_of_nonneg_left hi37 (by norm_num : (0 : ℝ) ≤ (40934037/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi38 (by norm_num : (0 : ℝ) ≤ (14952707/500000000000000)))
      (mul_le_mul_of_nonneg_left lo41 (by norm_num : (0 : ℝ) ≤ (43730049/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo42 (by norm_num : (0 : ℝ) ≤ (1140789/62500000000000)))
      (mul_le_mul_of_nonneg_left lo45 (by norm_num : (0 : ℝ) ≤ (18537353/500000000000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi46 (by norm_num : (0 : ℝ) ≤ (1208177/62500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi49 (by norm_num : (0 : ℝ) ≤ (5088887/125000000000000)))
      (mul_le_mul_of_nonneg_left lo50 (by norm_num : (0 : ℝ) ≤ (7089991/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi53 (by norm_num : (0 : ℝ) ≤ (23086653/500000000000000)))
      (mul_le_mul_of_nonneg_left hi54 (by norm_num : (0 : ℝ) ≤ (194223/10000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo57 (by norm_num : (0 : ℝ) ≤ (32467689/1000000000000000)))
      (mul_le_mul_of_nonneg_left hi60 (by norm_num : (0 : ℝ) ≤ (1399573/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi61 (by norm_num : (0 : ℝ) ≤ (7852511/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi62 (by norm_num : (0 : ℝ) ≤ (491033/20000000000000)))
      (mul_le_mul_of_nonneg_left hi64 (by norm_num : (0 : ℝ) ≤ (173519/31250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo66 (by norm_num : (0 : ℝ) ≤ (37592233/500000000000000)))
      (mul_le_mul_of_nonneg_left lo68 (by norm_num : (0 : ℝ) ≤ (723981/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo70 (by norm_num : (0 : ℝ) ≤ (5301427/62500000000000)))
      (mul_le_mul_of_nonneg_left lo72 (by norm_num : (0 : ℝ) ≤ (3709/62500000000000))))))))))
  linarith only [z,DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018
