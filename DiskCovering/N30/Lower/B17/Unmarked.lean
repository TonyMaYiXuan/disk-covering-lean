module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExit
public import DiskCovering.N30.Lower.B17.MotherChart
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenSurvivors

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D"=>M.diagram

/-- The surviving case has an actual eleven-shell block and no exterior ear. -/
theorem original (hm:M.diagram.m=30) (hb:M.diagram.B=17):
    ∃P:Data M.diagram.center (originalBlock M.root),Classification.OriginalShape.Shape M P ∧
      originalBlock M.root=Q D ∧ P.size=11 ∧ ears D=0:=by
  obtain ⟨P,S,whole,_,_,size,_,_,_⟩:=DiskCovering.N30.Lower.B17.RemainingRims.eleven_only M hm hb
  have marks:=DiskCovering.N30.Lower.B17.MotherChart.physical M P whole hm hb (Or.inr size) S
  have same:=marks.2.2.2.2.2.1
  have upper:=marks.2.2.2.2.2.2.1
  have zero:ears D=0:=by
    by_contra! positive
    apply MarkedEars.MarkedOneExit.excluded M hm hb
    omega
  exact ⟨P,S,whole,size,zero⟩

/-- Produce the placement and signed incidence data in this zero-ear chart. -/
theorem placed (hm:M.diagram.m=30) (hb:M.diagram.B=17):
    ∃(P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11)
      (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
      (a:Fin P.size) (p:Whole.Eleven.ElevenCatalog.Placement) (w:Whole.Eleven.ElevenWord.Code)
      (whole:originalBlock M.root=Q D),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      Classification.OriginalShape.Shape M P ∧ ears D=0 ∧ p.model.val<664 ∧
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧
      Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧
      DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model false=false:=by
  obtain ⟨P,S,whole,hk,none⟩:=original M hm hb
  obtain ⟨two,a,p,w,small,loc,H,_,_,_,flux,_,_⟩:=
    Whole.Eleven.ElevenSurvivors.original M P hk hm hb whole S false (by simpa using none)
  exact ⟨P,hk,two,a,p,w,whole,S,none,small,loc,H,flux⟩

end DiskCovering.N30.Lower.B17.Unmarked
