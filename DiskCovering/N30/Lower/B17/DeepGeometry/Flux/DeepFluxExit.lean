module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxBook
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxBook
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier

def countPaid (ear : Bool) : Nat :=
  ((List.finRange 664).filter fun m=>coverage profiles (Fin.castLE (by decide) m) ear).length

theorem counts : countPaid false=126 ∧ countPaid true=340 := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17)
variable (whole : originalBlock M.root=Q M.diagram)

include hm hb whole in
/-- No receiver word, individual face assignment or exterior ear location is
required. All tariffs refer to the two actual deep stars of this placement. -/
theorem physical (p : Placement) (place : Placed (g M C hk two) p)
    (ear : Bool) (mark : ears M.diagram=if ear then 1 else 0)
    (domain : coverage profiles p.model ear=true) : False := by
  obtain ⟨B,model,allows,ok⟩:=hit domain
  have T:=chart M C hk two p whole (Whole.Eleven.ElevenCatalog.physical M C hk two hm hb whole) place
  exact impossible M C hk two p T B model ok ear allows hm hb whole mark

include hm hb whole in
/-- The complete true center inventory supplies its own price test before
any exterior word is submitted to the remaining one-ear or zero-ear kernels. -/
theorem residue (S : Classification.OriginalShape.Shape M C) (ear : Bool)
    (mark : ears M.diagram=if ear then 1 else 0) :
    ∃(d : (deepSites M.diagram.center).card=2) (a : Fin C.size) (p : Placement),
      p.model.val<664 ∧ Placed (g M (rebase C a) hk d) p ∧ coverage profiles p.model ear=false := by
  obtain ⟨d,a,p,w,bound,put,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M C hk hm hb whole S
  refine ⟨d,a,p,bound,put,?_⟩
  cases eq:coverage profiles p.model ear with
  | false=>rfl
  | true=>exact (physical M (rebase C a) hk d hm hb whole p put ear mark eq).elim

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
