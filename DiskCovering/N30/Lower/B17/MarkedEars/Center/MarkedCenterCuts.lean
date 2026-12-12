module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapCases
public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterCuts
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Whole.Eleven.ElevenCatalog
open Rings.RingMesh Unmarked.ZeroTaxPhysical Unmarked.ZeroTaxAtlas Unmarked.Model.ZeroCutWords

/-- A measured rim chord carries at most eight owner steps. If the marked
port lies in its run, its complementary side contains only ordinary edges. -/
def allowed (fs:Cells) (d:Motion 11) (w:Code 11):Bool:=
  let v:=Unmarked.Eleven.ZeroElevenBase.word (DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w)
  !(Unmarked.ZeroMarkedCut.rejected fs v || Ears.Caps.EarCapCases.rejected fs v)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11)
variable (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem original (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (p:Placement) (lim:p.model.val<664)
    (placed:Placed (g M P hk two) p) (q:Motion 11) (w:Code 11)
    (H:Synchronized M P hk q whole w) (mark:w.ear=some (0,0)):
    allowed (eleven ⟨p.model.val,lim⟩) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=true:=by
  let u:=Unmarked.ZeroTaxOriginal.motion p
  let d:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  let v:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w
  let rwrd:=Unmarked.Eleven.ZeroElevenBase.word v
  have Z:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.original M P hk p whole hm hb one q w H mark
  have sync:Synchronized M P hk u whole rwrd:=Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p v Z
  let N:=Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have pass:=Unmarked.ZeroMarkedCut.physical M P hk whole hm hb one u N sync
  have extra:=Ears.Caps.EarCapCases.physical M P hk whole hm hb one u N sync
  change !(Unmarked.ZeroMarkedCut.rejected (eleven ⟨p.model.val,lim⟩) rwrd || Ears.Caps.EarCapCases.rejected (eleven ⟨p.model.val,lim⟩) rwrd)=true
  simp only [pass,extra,Bool.false_or]
  decide

end
end DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterCuts
