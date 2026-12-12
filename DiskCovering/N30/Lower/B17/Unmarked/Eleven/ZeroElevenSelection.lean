module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFinalTrials

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSelection
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
variable (whole : originalBlock M.root=Q M.diagram)

include hm hb in
/-- A surviving unmarked original diagram has one to four pure shell faces on its
measured central disk.  The same reindexing realizes both finite terminal tests. -/
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0) :
    ∃(two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Whole.Eleven.ElevenCatalog.Placement)
      (w : Whole.Eleven.ElevenWord.Code) (lim : p.model.val<664),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      let m:Fin 664:=⟨p.model.val,lim⟩
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧
      Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧ Whole.Eleven.ElevenWord.DegreeRules p.model w ∧
      (∃j,Whole.Eleven.ElevenWord.degree p.model w j≤5) ∧
      1≤(shellCaps 11 (eleven m)).card ∧ (shellCaps 11 (eleven m)).card≤4:=by
  obtain ⟨two,a,p,w,lim,placed,H,_,deg,low,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  let C:=Whole.Eleven.ElevenCatalog.rebase P a
  let m:Fin 664:=⟨p.model.val,lim⟩
  have realized:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.shape M P S a
  refine ⟨two,a,p,w,lim,placed,H,deg,low,?_,?_⟩
  · by_contra! short
    change (shellCaps 11 (eleven m)).card<1 at short
    have empty:shellCaps 11 (eleven m)=∅:=Finset.card_eq_zero.mp (by omega)
    exact DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBareThree.excluded M C hk two hm hb whole realized none p lim placed w H deg low empty
  · by_contra! many
    have hcard : (shellCaps 11 (eleven m)).card = (shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card := rfl
    change 4<(shellCaps 11 (eleven m)).card at many
    rw [hcard] at many
    exact DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMany.excluded M C hk two hm hb whole realized none p lim placed w H deg low (by omega)

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSelection
