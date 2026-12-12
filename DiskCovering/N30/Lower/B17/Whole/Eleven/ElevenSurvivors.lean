module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxExit
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxExit
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenSurvivors
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm in
theorem original (S : Classification.OriginalShape.Shape M P) (ear : Bool) (flag : ears D=if ear then 1 else 0) :
    ∃(two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Placement) (w : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.Code),
      let C:=rebase P a
      p.model.val<664 ∧ Placed (g M C hk two) p ∧ DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧
      DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.Mesh M C hk hb p w ∧ DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.DegreeRules p.model w ∧
      (∃v : Vertex,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.degree p.model w v≤5) ∧
      DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model ear=false ∧
      (∀j : Rim,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.advance w j=0 → Unmarked.ZeroFlux.priced p.model j ear=false) ∧
      (ear=true →
        ∃q : Rings.RingMesh.Motion 11,∃s : Rings.RingMesh.Code 11,s.ear=some (0,0) ∧
          Rings.RingMesh.Synchronized M C hk q whole s ∧ Rings.RingMesh.Mesh M C hk hb q s ∧
          MarkedEars.MarkedSource.paid s (MarkedEars.MarkedSource.triples (MarkedEars.MarkedSource.central (raw M C hk two) q
            (MarkedEars.MarkedSource.smaller (raw M C hk two) q)))=false) := by
  obtain ⟨two,a,p,w,lim,loc,sync,mesh,degs,low,_⟩:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  let C:=rebase P a
  refine ⟨two,a,p,w,lim,loc,sync,mesh,degs,low,?_,?_,?_⟩
  · cases h:DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model ear with
    | false=>rfl
    | true=>exact (DeepGeometry.Flux.DeepFlux.physical M C hk two hm hb whole p loc ear flag h).elim
  · exact Unmarked.ZeroFlux.no_zero M C hk two hm hb whole p loc w sync ear flag
  · intro e
    have one:ears D=1:=by simpa only [e,ite_true] using flag
    exact MarkedEars.MarkedSource.actual M C hk two hm hb whole one

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenSurvivors
