module

public import DiskCovering.N30.Lower.B18.Fans.Chart
meta import DiskCovering.N30.Lower.B18.Fans.Chart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.B18Actual.FanZeroReceiver

def ring : DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.Ring := ⟨[0,3,2,0,3,2,2,1,2,3],none⟩
def fan : Caps.B18Actual.CapModels.Center := ⟨[0,0,1,2,0,0,0],4,false⟩
def first : Planar.Radial.B18Actual.RadialSite.Four := DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.cone 0 12 17 18 23

private theorem paid : DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.check ring fan first=true := by native_decide

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (inner : Caps.B18Actual.CapBalanced.originalCenter M P hk x y=Caps.B18Actual.CapBalanced.core fan)
    (outer : K10.B18Actual.TenOuter.originalWord M P hk whole=DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.word ring) : False :=
  DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.excluded M P hk whole hb x y hm pair edge ring fan first paid inner outer

end
end DiskCovering.N30.Lower.B18.Fans.B18Actual.FanZeroReceiver
