module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Taxes.EarThreeTaxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Taxes.EarThreeTaxes
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenTaxes
open DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer Rings.RingMesh Caps.MarkedCapMarket Unmarked.ZeroTaxOriginal Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bills : certified (k:=10) Certificates.Three.Taxes.EarThreeTaxes.rows=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem possible (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (one:ears D=1)
    {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {v : Code 10}
    (A:Whole.Ten.TenLowMount.Installation M P hk three hb whole m p v) (q : Motion 10) (w : Code 10)
    (H:Synchronized M P hk q whole w) (tag:w.ear=some (0,0)) :
    atPrice Certificates.Three.Taxes.EarThreeTaxes.rows (Unmarked.ZeroTaxAtlas.ten m) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Whole.Ten.TenLowMount.motion p) q) w=false:=by
  let u:=Whole.Ten.TenLowMount.motion p
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  exact forbidden M P hk hm hb whole (Or.inl rfl) S one A.low u q s
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q) (ten_network M P whole hk three A) (ten_atlas m) w H tag _ bills

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenTaxes
