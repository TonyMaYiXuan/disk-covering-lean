module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarZero
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarZero

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarBareRates
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.FullStars.FullStarRates Whole.Eleven.ElevenCatalog

/-- Outward-rounded degree prices on the seventeen actual ordinary owner edges. -/
def units : List ℤ:=[5756644229,7474789731,7963117355,6887529567,6069839529,5602831403,3885290115,2118887500,2118887500,2118887500]
def rates (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key):ℚ:=(units.getD k.val 0:ℚ)/2^32
set_option maxRecDepth 200000 in
theorem ordinary : ∀k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll bare k (rates k)=true:=by native_decide

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- The full thirteen-star test on an arbitrary synchronized zero-ear original disk. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (none:ears D=0) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p) : DiskCovering.N30.Lower.B17.FullStars.FullStarZero.fails rates p.model w=false:=
  DiskCovering.N30.Lower.B17.FullStars.FullStarZero.actual M P hk two p whole hm hb none w H lim placed rates ordinary

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarBareRates
