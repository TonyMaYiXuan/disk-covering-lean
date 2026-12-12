module

public import DiskCovering.N6.Root.Derivatives.Block004

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Root.RootCircuit
open Derivatives.RootCircuit (d308_0 d308_1 d308_2 d309_0 d309_1 d309_2 d310_0 d310_1 d310_2)
open Ranges.RootCircuit (range1312 range1323 range1334 range1345 range1356 range1367 range1378 range675 range941)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

noncomputable def F0 := n69
noncomputable def F1 := n197
noncomputable def F2 := n277
noncomputable def T0 := n308
noncomputable def T1 := n309
noncomputable def T2 := n310
noncomputable def D00 := n675
noncomputable def D01 := n941
noncomputable def D02 := n1312
noncomputable def D10 := n1323
noncomputable def D11 := n1334
noncomputable def D12 := n1345
noncomputable def D20 := n1356
noncomputable def D21 := n1367
noncomputable def D22 := n1378
def a00 : ℚ := ((-30252701113450810126770917841881695822731423777614379126707 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
def a01 : ℚ := ((31713702872185209150189850659189443747319999602245330164283 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
def a02 : ℚ := ((-26731456823444378655270471873449317560491314934376210043933 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
def a10 : ℚ := ((-67110458631617963063753623517644141611882676979106631265427 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
def a11 : ℚ := ((-6682864205861094663817617968362329390122828733598222041853 : ℚ)/250000000000000000000000000000000000000000000000000000000000)
def a12 : ℚ := ((43229701145089014947091208414617520299230053058329101695893 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
def a20 : ℚ := ((-45758398133477972126410385924566882270577471566794030407159 : ℚ)/500000000000000000000000000000000000000000000000000000000000)
def a21 : ℚ := ((-303446311 : ℚ)/125000000000000000000000000000000000000000000000000000000000)
def a22 : ℚ := ((45067481897 : ℚ)/1000000000000000000000000000000000000000000000000000000000000)
theorem T0_deriv0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T0 ((u,p.1.2),p.2)) (D00 p) p.1.1 := d308_0 p hp
theorem D00_bound (p : Point3) (hp : InRootBox p) : |D00 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range675 p hp) (by norm_num [b675]) (by norm_num [b675])

theorem T0_deriv1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T0 ((p.1.1,u),p.2)) (D01 p) p.1.2 := d308_1 p hp
theorem D01_bound (p : Point3) (hp : InRootBox p) : |D01 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range941 p hp) (by norm_num [b941]) (by norm_num [b941])

theorem T0_deriv2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T0 (p.1,u)) (D02 p) p.2 := d308_2 p hp
theorem D02_bound (p : Point3) (hp : InRootBox p) : |D02 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1312 p hp) (by norm_num [b1312]) (by norm_num [b1312])

theorem T1_deriv0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T1 ((u,p.1.2),p.2)) (D10 p) p.1.1 := d309_0 p hp
theorem D10_bound (p : Point3) (hp : InRootBox p) : |D10 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1323 p hp) (by norm_num [b1323]) (by norm_num [b1323])

theorem T1_deriv1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T1 ((p.1.1,u),p.2)) (D11 p) p.1.2 := d309_1 p hp
theorem D11_bound (p : Point3) (hp : InRootBox p) : |D11 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1334 p hp) (by norm_num [b1334]) (by norm_num [b1334])

theorem T1_deriv2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T1 (p.1,u)) (D12 p) p.2 := d309_2 p hp
theorem D12_bound (p : Point3) (hp : InRootBox p) : |D12 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1345 p hp) (by norm_num [b1345]) (by norm_num [b1345])

theorem T2_deriv0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T2 ((u,p.1.2),p.2)) (D20 p) p.1.1 := d310_0 p hp
theorem D20_bound (p : Point3) (hp : InRootBox p) : |D20 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1356 p hp) (by norm_num [b1356]) (by norm_num [b1356])

theorem T2_deriv1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T2 ((p.1.1,u),p.2)) (D21 p) p.1.2 := d310_1 p hp
theorem D21_bound (p : Point3) (hp : InRootBox p) : |D21 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1367 p hp) (by norm_num [b1367]) (by norm_num [b1367])

theorem T2_deriv2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => T2 (p.1,u)) (D22 p) p.2 := d310_2 p hp
theorem D22_bound (p : Point3) (hp : InRootBox p) : |D22 p| ≤ (1:ℝ)/300 := by
  exact Exact.Interval.abs_le (range1378 p hp) (by norm_num [b1378]) (by norm_num [b1378])

theorem T0_center : |T0 rootCenter-(aCenter:ℝ)| ≤ (boxRadius:ℝ)/100 := by
  change |(aCenter:ℝ)+n287 rootCenter-(aCenter:ℝ)| ≤ _
  rw [add_sub_cancel_left]
  exact Exact.Interval.abs_le centerRange287 (by norm_num [cb287,boxRadius]) (by norm_num [cb287,boxRadius])

theorem T1_center : |T1 rootCenter-(bCenter:ℝ)| ≤ (boxRadius:ℝ)/100 := by
  change |(bCenter:ℝ)+n297 rootCenter-(bCenter:ℝ)| ≤ _
  rw [add_sub_cancel_left]
  exact Exact.Interval.abs_le centerRange297 (by norm_num [cb297,boxRadius]) (by norm_num [cb297,boxRadius])

theorem T2_center : |T2 rootCenter-(rCenter:ℝ)| ≤ (boxRadius:ℝ)/100 := by
  change |(rCenter:ℝ)+n307 rootCenter-(rCenter:ℝ)| ≤ _
  rw [add_sub_cancel_left]
  exact Exact.Interval.abs_le centerRange307 (by norm_num [cb307,boxRadius]) (by norm_num [cb307,boxRadius])

end DiskCovering.N6.Root.RootCircuit
