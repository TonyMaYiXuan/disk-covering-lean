module

public import DiskCovering.N6.Upper.Circuit.Ranges.Block001

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Upper.Circuit.UpperCircuit
open Ranges.UpperCircuit (upperRange105 upperRange111 upperRange115 upperRange120 upperRange124 upperRange130 upperRange134 upperRange144 upperRange149 upperRange154 upperRange158 upperRange162 upperRange166 upperRange172 upperRange178 upperRange180 upperRange184 upperRange188 upperRange198 upperRange205 upperRange212 upperRange218 upperRange222 upperRange29 upperRange32 upperRange39 upperRange47 upperRange50 upperRange57 upperRange67 upperRange73 upperRange83 upperRange89 upperRange95)
open Root (InRootBox)
open Root (Point3)
open Exact.Interval Root.RootCircuit Root.Derivatives.RootCircuit Root.Ranges.RootCircuit
open scoped Exact.Interval.ArithmeticDAG

theorem positive0 (p : Point3) (hp : InRootBox p) : 0 < u29 p := by
  have h := (upperRange29 p hp).1
  have h0 : (0:ℝ) < ((ub29.lo : ℚ):ℝ) := by norm_num [ub29]
  exact lt_of_lt_of_le h0 h

theorem positive1 (p : Point3) (hp : InRootBox p) : 0 < u32 p := by
  have h := (upperRange32 p hp).1
  have h0 : (0:ℝ) < ((ub32.lo : ℚ):ℝ) := by norm_num [ub32]
  exact lt_of_lt_of_le h0 h

theorem positive2 (p : Point3) (hp : InRootBox p) : 0 < u39 p := by
  have h := (upperRange39 p hp).1
  have h0 : (0:ℝ) < ((ub39.lo : ℚ):ℝ) := by norm_num [ub39]
  exact lt_of_lt_of_le h0 h

theorem positive3 (p : Point3) (hp : InRootBox p) : 0 < u47 p := by
  have h := (upperRange47 p hp).1
  have h0 : (0:ℝ) < ((ub47.lo : ℚ):ℝ) := by norm_num [ub47]
  exact lt_of_lt_of_le h0 h

theorem positive4 (p : Point3) (hp : InRootBox p) : 0 < u50 p := by
  have h := (upperRange50 p hp).1
  have h0 : (0:ℝ) < ((ub50.lo : ℚ):ℝ) := by norm_num [ub50]
  exact lt_of_lt_of_le h0 h

theorem positive5 (p : Point3) (hp : InRootBox p) : 0 < u57 p := by
  have h := (upperRange57 p hp).1
  have h0 : (0:ℝ) < ((ub57.lo : ℚ):ℝ) := by norm_num [ub57]
  exact lt_of_lt_of_le h0 h

theorem positive6 (p : Point3) (hp : InRootBox p) : 0 < u67 p := by
  have h := (upperRange67 p hp).1
  have h0 : (0:ℝ) < ((ub67.lo : ℚ):ℝ) := by norm_num [ub67]
  exact lt_of_lt_of_le h0 h

theorem positive7 (p : Point3) (hp : InRootBox p) : 0 < u73 p := by
  have h := (upperRange73 p hp).1
  have h0 : (0:ℝ) < ((ub73.lo : ℚ):ℝ) := by norm_num [ub73]
  exact lt_of_lt_of_le h0 h

theorem positive8 (p : Point3) (hp : InRootBox p) : 0 < u83 p := by
  have h := (upperRange83 p hp).1
  have h0 : (0:ℝ) < ((ub83.lo : ℚ):ℝ) := by norm_num [ub83]
  exact lt_of_lt_of_le h0 h

theorem positive9 (p : Point3) (hp : InRootBox p) : 0 < u89 p := by
  have h := (upperRange89 p hp).1
  have h0 : (0:ℝ) < ((ub89.lo : ℚ):ℝ) := by norm_num [ub89]
  exact lt_of_lt_of_le h0 h

theorem positive10 (p : Point3) (hp : InRootBox p) : 0 < u95 p := by
  have h := (upperRange95 p hp).1
  have h0 : (0:ℝ) < ((ub95.lo : ℚ):ℝ) := by norm_num [ub95]
  exact lt_of_lt_of_le h0 h

theorem positive11 (p : Point3) (hp : InRootBox p) : 0 < u105 p := by
  have h := (upperRange105 p hp).1
  have h0 : (0:ℝ) < ((ub105.lo : ℚ):ℝ) := by norm_num [ub105]
  exact lt_of_lt_of_le h0 h

theorem positive12 (p : Point3) (hp : InRootBox p) : 0 < u111 p := by
  have h := (upperRange111 p hp).1
  have h0 : (0:ℝ) < ((ub111.lo : ℚ):ℝ) := by norm_num [ub111]
  exact lt_of_lt_of_le h0 h

theorem positive13 (p : Point3) (hp : InRootBox p) : 0 < u32 p := by
  have h := (upperRange32 p hp).1
  have h0 : (0:ℝ) < ((ub32.lo : ℚ):ℝ) := by norm_num [ub32]
  exact lt_of_lt_of_le h0 h

theorem positive14 (p : Point3) (hp : InRootBox p) : 0 < u95 p := by
  have h := (upperRange95 p hp).1
  have h0 : (0:ℝ) < ((ub95.lo : ℚ):ℝ) := by norm_num [ub95]
  exact lt_of_lt_of_le h0 h

theorem positive15 (p : Point3) (hp : InRootBox p) : 0 < u115 p := by
  have h := (upperRange115 p hp).1
  have h0 : (0:ℝ) < ((ub115.lo : ℚ):ℝ) := by norm_num [ub115]
  exact lt_of_lt_of_le h0 h

theorem positive16 (p : Point3) (hp : InRootBox p) : 0 < u120 p := by
  have h := (upperRange120 p hp).1
  have h0 : (0:ℝ) < ((ub120.lo : ℚ):ℝ) := by norm_num [ub120]
  exact lt_of_lt_of_le h0 h

theorem positive17 (p : Point3) (hp : InRootBox p) : 0 < u124 p := by
  have h := (upperRange124 p hp).1
  have h0 : (0:ℝ) < ((ub124.lo : ℚ):ℝ) := by norm_num [ub124]
  exact lt_of_lt_of_le h0 h

theorem positive18 (p : Point3) (hp : InRootBox p) : 0 < u130 p := by
  have h := (upperRange130 p hp).1
  have h0 : (0:ℝ) < ((ub130.lo : ℚ):ℝ) := by norm_num [ub130]
  exact lt_of_lt_of_le h0 h

theorem positive19 (p : Point3) (hp : InRootBox p) : 0 < u134 p := by
  have h := (upperRange134 p hp).1
  have h0 : (0:ℝ) < ((ub134.lo : ℚ):ℝ) := by norm_num [ub134]
  exact lt_of_lt_of_le h0 h

theorem positive20 (p : Point3) (hp : InRootBox p) : 0 < u144 p := by
  have h := (upperRange144 p hp).1
  have h0 : (0:ℝ) < ((ub144.lo : ℚ):ℝ) := by norm_num [ub144]
  exact lt_of_lt_of_le h0 h

theorem positive21 (p : Point3) (hp : InRootBox p) : 0 < u149 p := by
  have h := (upperRange149 p hp).1
  have h0 : (0:ℝ) < ((ub149.lo : ℚ):ℝ) := by norm_num [ub149]
  exact lt_of_lt_of_le h0 h

theorem positive22 (p : Point3) (hp : InRootBox p) : 0 < u154 p := by
  have h := (upperRange154 p hp).1
  have h0 : (0:ℝ) < ((ub154.lo : ℚ):ℝ) := by norm_num [ub154]
  exact lt_of_lt_of_le h0 h

theorem positive23 (p : Point3) (hp : InRootBox p) : 0 < u158 p := by
  have h := (upperRange158 p hp).1
  have h0 : (0:ℝ) < ((ub158.lo : ℚ):ℝ) := by norm_num [ub158]
  exact lt_of_lt_of_le h0 h

theorem positive24 (p : Point3) (hp : InRootBox p) : 0 < u162 p := by
  have h := (upperRange162 p hp).1
  have h0 : (0:ℝ) < ((ub162.lo : ℚ):ℝ) := by norm_num [ub162]
  exact lt_of_lt_of_le h0 h

theorem positive25 (p : Point3) (hp : InRootBox p) : 0 < u134 p := by
  have h := (upperRange134 p hp).1
  have h0 : (0:ℝ) < ((ub134.lo : ℚ):ℝ) := by norm_num [ub134]
  exact lt_of_lt_of_le h0 h

theorem positive26 (p : Point3) (hp : InRootBox p) : 0 < u158 p := by
  have h := (upperRange158 p hp).1
  have h0 : (0:ℝ) < ((ub158.lo : ℚ):ℝ) := by norm_num [ub158]
  exact lt_of_lt_of_le h0 h

theorem positive27 (p : Point3) (hp : InRootBox p) : 0 < u166 p := by
  have h := (upperRange166 p hp).1
  have h0 : (0:ℝ) < ((ub166.lo : ℚ):ℝ) := by norm_num [ub166]
  exact lt_of_lt_of_le h0 h

theorem positive28 (p : Point3) (hp : InRootBox p) : 0 < u172 p := by
  have h := (upperRange172 p hp).1
  have h0 : (0:ℝ) < ((ub172.lo : ℚ):ℝ) := by norm_num [ub172]
  exact lt_of_lt_of_le h0 h

theorem positive29 (p : Point3) (hp : InRootBox p) : 0 < u178 p := by
  have h := (upperRange178 p hp).1
  have h0 : (0:ℝ) < ((ub178.lo : ℚ):ℝ) := by norm_num [ub178]
  exact lt_of_lt_of_le h0 h

theorem positive30 (p : Point3) (hp : InRootBox p) : 0 < u180 p := by
  have h := (upperRange180 p hp).1
  have h0 : (0:ℝ) < ((ub180.lo : ℚ):ℝ) := by norm_num [ub180]
  exact lt_of_lt_of_le h0 h

theorem positive31 (p : Point3) (hp : InRootBox p) : 0 < u115 p := by
  have h := (upperRange115 p hp).1
  have h0 : (0:ℝ) < ((ub115.lo : ℚ):ℝ) := by norm_num [ub115]
  exact lt_of_lt_of_le h0 h

theorem positive32 (p : Point3) (hp : InRootBox p) : 0 < u29 p := by
  have h := (upperRange29 p hp).1
  have h0 : (0:ℝ) < ((ub29.lo : ℚ):ℝ) := by norm_num [ub29]
  exact lt_of_lt_of_le h0 h

theorem positive33 (p : Point3) (hp : InRootBox p) : 0 < u89 p := by
  have h := (upperRange89 p hp).1
  have h0 : (0:ℝ) < ((ub89.lo : ℚ):ℝ) := by norm_num [ub89]
  exact lt_of_lt_of_le h0 h

theorem positive34 (p : Point3) (hp : InRootBox p) : 0 < u184 p := by
  have h := (upperRange184 p hp).1
  have h0 : (0:ℝ) < ((ub184.lo : ℚ):ℝ) := by norm_num [ub184]
  exact lt_of_lt_of_le h0 h

theorem positive35 (p : Point3) (hp : InRootBox p) : 0 < u188 p := by
  have h := (upperRange188 p hp).1
  have h0 : (0:ℝ) < ((ub188.lo : ℚ):ℝ) := by norm_num [ub188]
  exact lt_of_lt_of_le h0 h

theorem positive36 (p : Point3) (hp : InRootBox p) : 0 < u198 p := by
  have h := (upperRange198 p hp).1
  have h0 : (0:ℝ) < ((ub198.lo : ℚ):ℝ) := by norm_num [ub198]
  exact lt_of_lt_of_le h0 h

theorem positive37 (p : Point3) (hp : InRootBox p) : 0 < u205 p := by
  have h := (upperRange205 p hp).1
  have h0 : (0:ℝ) < ((ub205.lo : ℚ):ℝ) := by norm_num [ub205]
  exact lt_of_lt_of_le h0 h

theorem positive38 (p : Point3) (hp : InRootBox p) : 0 < u212 p := by
  have h := (upperRange212 p hp).1
  have h0 : (0:ℝ) < ((ub212.lo : ℚ):ℝ) := by norm_num [ub212]
  exact lt_of_lt_of_le h0 h

theorem positive39 (p : Point3) (hp : InRootBox p) : 0 < u218 p := by
  have h := (upperRange218 p hp).1
  have h0 : (0:ℝ) < ((ub218.lo : ℚ):ℝ) := by norm_num [ub218]
  exact lt_of_lt_of_le h0 h

theorem positive40 (p : Point3) (hp : InRootBox p) : 0 < u222 p := by
  have h := (upperRange222 p hp).1
  have h0 : (0:ℝ) < ((ub222.lo : ℚ):ℝ) := by norm_num [ub222]
  exact lt_of_lt_of_le h0 h

end DiskCovering.N6.Upper.Circuit.UpperCircuit
