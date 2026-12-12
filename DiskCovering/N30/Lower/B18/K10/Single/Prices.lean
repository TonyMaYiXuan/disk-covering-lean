module

public import DiskCovering.N30.Lower.B18.K10.Single.Index
public import DiskCovering.N30.Lower.B18.K10.Single.CapBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSinglePrices
def blocked (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  a==2 && b==5 && DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit (DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock
variable {ρ : ℝ} (M : StrictModel ρ)
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    blocked T.a T.b c R=false:=by
  simp only [blocked,DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.physical M T hb hm _ src,Bool.and_false]
end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSinglePrices
