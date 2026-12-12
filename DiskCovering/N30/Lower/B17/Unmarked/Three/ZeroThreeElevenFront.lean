module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBare
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroAngleSource
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroAngleSource
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBare

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def remaining := (domain 11).filter (Model.ZeroAngleSource.annular 11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem axes : (allDigits 11 17).all (checkedRep 11)=true:=by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem counts : (domain 11).length=20066 ∧ remaining.length=12336:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) : rep (word w)∈remaining:=by
  have wide:=Eleven.ZeroElevenBare.three M P hk two hm hb whole S no p lim place w H d l
  have un:w.ear=Option.none:=by have h:=H.flag;cases e:w.ear <;> simp_all
  refine List.mem_filter.mpr ⟨membership (word w) un H.total axes wide,?_⟩
  exact Model.ZeroAngleSource.rim M P hk hb whole hm no (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p)
    (Eleven.ZeroElevenBase.sync M P hk whole p w H) (firstThree (word w)) _ (readWord _ _)

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
