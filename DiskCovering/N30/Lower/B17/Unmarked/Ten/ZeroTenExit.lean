module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenBoxes
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenMulti

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenExit
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

/-- On a ten-shell unmarked installation every width is covered, including a three-step rim
and every possible number of actual pure-shell triangles. -/
theorem excluded {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) : False:=by
  by_cases small:(shellCaps 10 (ten m)).card≤1
  · exact Three.ZeroThreeTenBoxes.excluded M P hk threeCount hm hb whole S none K small
  · exact Three.ZeroThreeTenMulti.excluded M P hk threeCount hm hb whole S none K (by omega)

end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenExit
