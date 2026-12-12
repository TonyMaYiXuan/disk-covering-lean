module

public import DiskCovering.N16.Root.Derivatives.Block002

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N16.Root.Circuit
open Derivatives.Circuit (d288_0 d288_1 d289_0 d289_1)
open Ranges.Circuit (range1100 range1107 range1114 range615)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

noncomputable def Ft := n275
noncomputable def T0 := n288
noncomputable def T1 := n289
noncomputable def D00 := n615
noncomputable def D01 := n1100
noncomputable def D10 := n1107
noncomputable def D11 := n1114
def a00 : ℚ := ((2358221635359561700290249490854482383004952967687648871544285501181140639532061 : ℚ)/20000000000000000000000000000000000000000000000000000000000000000000000000000000)
def a01 : ℚ := ((1334570637630098647752084072515290397828280152337911192066392182833006162869019 : ℚ)/6250000000000000000000000000000000000000000000000000000000000000000000000000000)
def a10 : ℚ := ((61942855629535327980319080318028122539324323326829468460324695847485749111943739 : ℚ)/100000000000000000000000000000000000000000000000000000000000000000000000000000000)
def a11 : ℚ := ((-1 : ℚ)/100000000000000000000000000000000000000000000000000000000000000000000000000000000)
theorem T0_deriv0 (p : Point) (hp : InRootBox p.1 p.2) :
    HasDerivAt (fun u => T0 (u,p.2)) (D00 p) p.1 := d288_0 p hp
theorem D00_bound (p : Point) (hp : InRootBox p.1 p.2) : |D00 p| ≤ (1:ℝ)/100 := by
  exact Exact.Interval.abs_le (range615 p hp) (by norm_num [b615]) (by norm_num [b615])

theorem T0_deriv1 (p : Point) (hp : InRootBox p.1 p.2) :
    HasDerivAt (fun u => T0 (p.1,u)) (D01 p) p.2 := d288_1 p hp
theorem D01_bound (p : Point) (hp : InRootBox p.1 p.2) : |D01 p| ≤ (1:ℝ)/100 := by
  exact Exact.Interval.abs_le (range1100 p hp) (by norm_num [b1100]) (by norm_num [b1100])

theorem T1_deriv0 (p : Point) (hp : InRootBox p.1 p.2) :
    HasDerivAt (fun u => T1 (u,p.2)) (D10 p) p.1 := d289_0 p hp
theorem D10_bound (p : Point) (hp : InRootBox p.1 p.2) : |D10 p| ≤ (1:ℝ)/100 := by
  exact Exact.Interval.abs_le (range1107 p hp) (by norm_num [b1107]) (by norm_num [b1107])

theorem T1_deriv1 (p : Point) (hp : InRootBox p.1 p.2) :
    HasDerivAt (fun u => T1 (p.1,u)) (D11 p) p.2 := d289_1 p hp
theorem D11_bound (p : Point) (hp : InRootBox p.1 p.2) : |D11 p| ≤ (1:ℝ)/100 := by
  exact Exact.Interval.abs_le (range1114 p hp) (by norm_num [b1114]) (by norm_num [b1114])

theorem T0_center : |T0 (tCenter,RCenter)-(tCenter:ℝ)| ≤ (boxRadius:ℝ)/100 := by
  change |(tCenter:ℝ)+n281 (tCenter,RCenter)-(tCenter:ℝ)| ≤ _
  rw [add_sub_cancel_left]
  exact Exact.Interval.abs_le centerRange281 (by norm_num [cb281,boxRadius]) (by norm_num [cb281,boxRadius])

theorem T1_center : |T1 (tCenter,RCenter)-(RCenter:ℝ)| ≤ (boxRadius:ℝ)/100 := by
  change |(RCenter:ℝ)+n287 (tCenter,RCenter)-(RCenter:ℝ)| ≤ _
  rw [add_sub_cancel_left]
  exact Exact.Interval.abs_le centerRange287 (by norm_num [cb287,boxRadius]) (by norm_num [cb287,boxRadius])


end DiskCovering.N16.Root.Circuit
