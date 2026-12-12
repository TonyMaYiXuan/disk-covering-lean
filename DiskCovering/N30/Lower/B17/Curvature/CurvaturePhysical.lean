module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical
open DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord

abbrev fails := FullStars.FullStarOne.rejects rate (price 0) (price 1) (price 2)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p):fails p.model w=false:=
  FullStars.FullStarOne.at_rate M P hk two hb p whole hm one w H lim placed rate
    (List.all_eq_true.mp FullStars.FullStarRates.checked FullStars.FullStarRates.curvatureOne (by simp)) rfl
    (price 0) (price 1) (price 2) ordinary neighbor cut

end
end DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical
