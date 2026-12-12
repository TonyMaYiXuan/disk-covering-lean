module

public import DiskCovering.N30.Lower.B18.K10.Single.All
meta import DiskCovering.N30.Lower.B18.K10.Single.All

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleClosure
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- Only the nine least positively oriented central labelings enter the finite
receiver recursion. Its price index is rebuilt from certified sparse original rods. -/
theorem closed : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleAll.completeFast=true:=by
  native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

include hb in
theorem excluded (hm : M.diagram.m=30) (a : T.a=2) (b : T.b=5) : False:=by
  by_cases empty:ears D=0
  · obtain ⟨U,x,y,c,on,src,canon,_,_,_⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.from_remaining M T hm hb
    have lo:=x.trans a
    have hi:=y.trans b
    rw [lo,hi] at on
    exact DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleAll.of_checkedFast M U hb hm lo hi empty c on src canon closed
  · have one:ears D=1:=by have few:=T.ears_max;omega
    exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenFiveEight.excluded M T hb hm one a b

end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleClosure
