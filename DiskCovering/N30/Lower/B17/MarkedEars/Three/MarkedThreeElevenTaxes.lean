module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
public import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
meta import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeElevenTaxes
open DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer Rings.RingMesh Caps.MarkedCapMarket Unmarked.ZeroTaxOriginal Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bills : certified (k:=11) Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes.rows=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem possible (two:(deepSites M.diagram.center).card=2) (S:Classification.OriginalShape.Shape M P) (one:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) (p:Whole.Eleven.ElevenCatalog.Placement)
    (bound:p.model.val<664) (placed:Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (q : Motion 11) (w : Code 11) (H:Synchronized M P hk q whole w) (tag:w.ear=some (0,0)) :
    atPrice Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes.rows (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,bound⟩)
      (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=false:=by
  let u:=Unmarked.ZeroTaxOriginal.motion p
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  exact forbidden M P hk hm hb whole (Or.inr rfl) S one low u q s
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q) (eleven_network M P whole hk two hm hb p bound placed)
    (eleven_atlas ⟨p.model.val,bound⟩) w H tag _ bills

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeElevenTaxes
