module

public import DiskCovering.N30.Lower.B18.K10.Stars.Zero
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitchPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCommon
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.FullStars B17.FullStars.FullStarRates
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem zero (hm : M.diagram.m=30) (hb : M.diagram.B=18) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (noEar : ears D=0) :
    ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b,
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∧
      DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole)
        bare none (B17.FullStars.FullStarSwitch.cost false)=false:=by
  obtain ⟨c,on,actual⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  exact ⟨c,on,actual,DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.physical M T hb hm noEar _ actual bare Option.none (B17.FullStars.FullStarSwitch.cost false)
    (B17.FullStars.FullStarSwitch.checked false)⟩
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCommon
