module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenCaps
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

theorem excluded {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0) {m : Fin 1976}
    {p : Whole.Ten.TenContours.Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
    (bound : ∀i,advance w i≤2) (capped : (shellCaps 10 (ten m)).Nonempty) : False:=by
  have positive:=Finset.card_pos.mpr capped
  by_cases one:(shellCaps 10 (ten m)).card=1
  · exact DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne.excluded M P hk three hm hb whole S none A bound one
  · exact DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.excluded M P hk three hm hb whole S none A bound (by omega)

end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenCaps
