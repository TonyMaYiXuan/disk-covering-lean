module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarked
public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRates
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Whole.Eleven.ElevenWord Whole.Eleven.ElevenCatalog

abbrev fails := DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarked.fails DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices.price

theorem checked (a:Fin 3) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (l r:Bool):
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.check (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.canonicalMode a l r) k (l || r) (l && r)
      (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices.price a k l r)=true:=by
  have h:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.canonicalMode a l r=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices.cas a l r:=by
    fin_cases a <;> cases l <;> cases r <;> rfl
  rw [h]
  exact DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices.checked a k l r

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- The common signed original-star comparison on any genuinely placed one-ear model. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (placed:Placed (g M P hk two) p):fails p.model w=false:=
  DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarked.actual M P hk two hb p whole hm one w H lim placed DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPrices.price checked

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRates
