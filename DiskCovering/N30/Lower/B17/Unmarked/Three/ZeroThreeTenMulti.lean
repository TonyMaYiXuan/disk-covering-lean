module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenMulti
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def test (m : Fin 1976) :=
  if 2≤(shellCaps 10 (ten m)).card then (remaining m).isEmpty else true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all : ∀m : Fin 1976,test m=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) (multi : 2≤(shellCaps 10 (ten m)).card) : False:=by
  have bound:=all m
  rw [test,ite_eq_left multi] at bound
  obtain ⟨e,mem,_⟩:=physical M P hk threeCount hm hb whole S none K
  cases a:remaining m <;> simp_all

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenMulti
