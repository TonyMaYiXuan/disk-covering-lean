module

public import DiskCovering.N20.Lower.Classification.LabelledModelToTarget

@[expose] public section

/-! The geometric output of the actual cap/fan construction while keeping
the complete actual labelled core.  The 36-core orbit theorem remains an
independent actual geometric theorem; the supplementary finite entrance
avoids changing the whole annulus solely to choose its representative. -/

namespace DiskCovering.N20.Lower.Classification

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.LiteralTransport DiskCovering.N20.Lower.Classification.NormalForms
noncomputable section

structure ActualLabelledPresentation {R : ℝ} (D : Data R) where
  branch : Fin 5
  parameter : Parameter
  presented : LabelledPresentation branch parameter
  dimension : ℕ
  actual_boundary : D.cycle.count=dimension+1
  branch_boundary : (CoreData.actual branch).boundary=dimension+1
  labels : Fin D.prepared.m ≃ Fin 20
  owners : Fin (dimension+1) ≃ Fin (dimension+1)
  reflected : Bool
  owner_binding : ∀ i,
    (labels (D.cycle.owner (LiteralTransport.Actual.ownerIndex D actual_boundary i))).val=(owners i).val
  cycle_binding : ∀ i,if reflected then
    owners (finRotate (dimension+1) i)=(finRotate (dimension+1)).symm (owners i)
    else owners (finRotate (dimension+1) i)=finRotate (dimension+1) (owners i)
  all_faces : NormalForms.ActualModel.faces D labels=
    model (dimension+1) (CoreData.actual branch).circle parameter

namespace ActualLabelledPresentation

variable {R : ℝ} {D : Data R} (P : ActualLabelledPresentation D)

include P in
theorem twenty : D.prepared.m=20 := by
  have h := Fintype.card_congr P.labels
  simpa only [Fintype.card_fin] using h

/-- Every remaining continuous, finite-filter and transport obligation is
discharged from the original complete face identity. -/
theorem toCensusOutput {D : Data radius} (P : ActualLabelledPresentation D) :
    Nonempty (DiskCovering.N20.Lower.Classification.ProofInterface.CensusOutput D) := by
  apply censusOutput_of_labelled_actual_model D P.twenty P.actual_boundary
    P.branch P.parameter P.presented P.branch_boundary
    P.labels P.owners P.reflected P.owner_binding P.cycle_binding
  rw [P.branch_boundary]
  exact P.all_faces.symm

end ActualLabelledPresentation
end
end DiskCovering.N20.Lower.Classification
