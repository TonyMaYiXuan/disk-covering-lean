module

public import DiskCovering.N30.Lower.B18.K10.Directed
meta import DiskCovering.N30.Lower.B18.K10.Directed

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Directed.B18Actual.TenDirectedCases
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

/-- Three single caps. The positive short fan runs from shell nine through zero
and two to shell three. The long fan traverses the complementary arc. -/
def three : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code:=⟨{0,2,3,4,6,8,9},9,3,false⟩
def ring : Fans.B18Actual.FanChart.Ring:=⟨[1,1,2,2,2,2,2,2,2,2],none⟩

set_option maxRecDepth 200000 in
theorem priced : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks three ring 0=true:=by
  unfold DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks
  native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)

include hb in
theorem excludes (hm : M.diagram.m=30)
    (center : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center three=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (mount : Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag=ring) : False:=by
  have h:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.original M T hb hm three center 0
  rw [mount,priced] at h
  contradiction
end
end DiskCovering.N30.Lower.B18.K10.Directed.B18Actual.TenDirectedCases
