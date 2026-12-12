module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarOne
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitchPrices
public import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighborPrices
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCutPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarOneRates
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.FullStars.FullStarRates Whole.Eleven.ElevenCatalog

abbrev fails := DiskCovering.N30.Lower.B17.FullStars.FullStarOne.fails (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cost true) DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.cost DiskCovering.N30.Lower.B17.FullStars.FullStarCut.cost

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- The unmarked thirteen-star tariff on all ordinary, adjacent and cut ports of the same one-ear disk. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p):fails p.model w=false:=
  DiskCovering.N30.Lower.B17.FullStars.FullStarOne.actual M P hk two hb p whole hm one w H lim placed
    (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cost true) DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.cost DiskCovering.N30.Lower.B17.FullStars.FullStarCut.cost
    (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checked true) DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checked DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checked

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarOneRates
