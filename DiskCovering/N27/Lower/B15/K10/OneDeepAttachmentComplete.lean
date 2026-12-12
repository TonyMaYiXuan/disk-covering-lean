module

public import DiskCovering.N27.Lower.B15.OneDeep.Geometry
public import DiskCovering.N27.Lower.B15.K10.Bundle02
public import DiskCovering.N27.Lower.B15.K10.Single.Sound

@[expose] public section

/-! The entire (15,10,1,1) parent.  The unique outside physical site
keeps label 25 and the unique deep physical site keeps label 26.  The
proved attachment collar chooses a genuine original gap-2/3 outer state,
then the complete actual central graph enters the checked finite cover. -/

namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenOneDeepAttachmentComplete
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus OneDeep.Classification.B15OneDeepOuter OneDeep.Classification.B15OneDeepFinite
open OneDeep.Classification.B15OneDeepGeometry DiskCovering.N27.Lower.Classification.BoundarySourceRealization
noncomputable section
set_option maxHeartbeats 400000

attribute [local irreducible] DiskCovering.N27.Lower.Classification.OneDeepGraph.family DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table
  OneDeep.Data.Classification.B15OneDeepData.Ten.clauses
variable {R : ℝ} (C : ActualCompetitor R)

theorem excluded (hB : C.owners.card=15) (hk : C.interfaceShell.card=10)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=1) : False := by
  obtain ⟨i,r,hi⟩ := DiskCovering.N27.Lower.B15.Classification.B15HighOrderedClassification.ten_relabel C hB hk (by omega)
  let w : DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.Word 10 := DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3 i
  let D : ActualBoundaryDiagram C (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w) :=
    { owner_count:=hB,shell_count:=hk,
      relabel:=toBoundary (by decide) (by decide) (by decide) r,support_binding:=hi }
  let X := Residual.AttachmentBoundary.outside C ha
  let v := vertex D X
  obtain ⟨s,hs,hF⟩ := DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentState.ten_actual i D r rfl ha v
    (vertex_owner D X) (vertex_shell D (by decide) X) (vertex_outside D rfl X)
  let F := outerFaces w s∪ownerEdges
  have hF' : FacesRealized C v F := add_owner_edges D X hF
  let G := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep
  have hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 10 (by decide) :=
    DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_mem D hdeep (by decide) DiskCovering.N27.Lower.Classification.OneDeepCentralReindex.checked_ten
  have hnecessary : admissible w F G=true :=
    admissible_actual D r rfl (by decide) X hdeep (by omega) F hF'
  obtain ⟨j,hj⟩ := Single.Classification.B15SingleTen.covered i s hs G hG hnecessary
  exact clause_excluded D r rfl (by decide) (by decide) X
    (fun _ => Residual.AttachmentBoundary.outside_mem C ha) hdeep F hF' (OneDeep.Data.Classification.B15OneDeepData.Ten.clauses j)
    (Single.Classification.B15SingleTen.clauses_checked j) hj

end
end DiskCovering.N27.Lower.B15.K10.Classification.B15TenOneDeepAttachmentComplete

namespace DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (blockDeep interfaceShell outsideBlock owners)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
noncomputable section
theorem fifteen_ten_oneDeep_attachment_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=10)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=1) : False :=
  DiskCovering.N27.Lower.B15.K10.Classification.B15TenOneDeepAttachmentComplete.excluded C hB hk hdeep ha
end
end DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
