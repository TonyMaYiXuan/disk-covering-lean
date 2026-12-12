module

public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord
public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRates
public import DiskCovering.N30.Lower.B17.Curvature.CurvatureExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Whole.Eleven.ElevenCatalog

def admits (m:Fin 1038) (d:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11):Bool:=
  let v:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w
  !FullStars.FullStarOneRates.fails m v && !FullStars.Marked.FullStarMarkedRates.fails m v && !Curvature.CurvaturePhysical.fails m v && decide (Curvature.CurvatureMass.energy (FullStars.FullStarModel.key m v)≤21)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- All three area accounts use one orientation and the same unique ear of the placed centre. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (q:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11)
    (H:Rings.RingMesh.Synchronized M P hk q whole w) (tag:w.ear=some (0,0)) (lim:p.model.val<664)
    (placed:Placed (g M P hk two) p):admits p.model (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=true:=by
  let v:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w
  have V:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.original M P hk p whole hm hb one q w H tag
  have energy:=Curvature.CurvatureExit.physical M P hk two p whole hm hb one v V lim placed
  change !FullStars.FullStarOneRates.fails p.model v && !FullStars.Marked.FullStarMarkedRates.fails p.model v &&
    !Curvature.CurvaturePhysical.fails p.model v && decide (Curvature.CurvatureMass.energy (FullStars.FullStarModel.key p.model v)≤21)=true
  simp only [FullStars.FullStarOneRates.physical M P hk two p whole hm hb one v V lim placed,
    FullStars.Marked.FullStarMarkedRates.physical M P hk two p whole hm hb one v V lim placed,
    Curvature.CurvaturePhysical.physical M P hk two p whole hm hb one v V lim placed,decide_eq_true energy,Bool.not_false,Bool.true_and]
  decide

end
end DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars
