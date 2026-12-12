module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairReceivers
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical

def budget (b : Bool) (W : Word) : ℚ:=(8.09+2*DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b)*(2*3.141592)-18*1.5968+(Degrees.B18Actual.TenDegreeScore.score W:ℚ)/10000
def blocked (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (W : Word) := [true,false].any (fun b=>DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.checkAt (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) b (budget b W))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.actual M T hb

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) : blocked c W=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨b,_,yes⟩:=List.any_eq_true.mp yes
  have base:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  obtain ⟨size,_,_⟩:=of_decide_eq_true base.1
  obtain ⟨e,physical⟩:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.chart M T hb hm _ src size
  have charge:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairSum.total D (M.diagram.rho_lt.trans radius_lt_upperRadius) (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairExit.fee M T b) J b
    (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairExit.named M T hb b) _ _ e physical (budget b W) yes
  rw [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairExit.account] at charge
  have outer:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  have score:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
  cases b <;> norm_num [budget,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q] at charge outer <;> linarith only [charge,outer,score,Real.pi_gt_d6]
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairReceivers
