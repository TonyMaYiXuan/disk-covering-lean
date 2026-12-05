module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats
public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepGeometry
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Sound

@[expose] public section

/-! The entire (15,11,1,0) parent is excluded from the actual competitor.
Its original shell supports select one complete ordered word, its real
global ear selects one full annulus, and its complete one-deep complex
selects a finite source clause.  Every label uses the same injective
27-site map throughout all three selections. -/

namespace DiskCovering.N27.Classification.B15ElevenOneDeepComplete
open Exact BoundaryDihedral B15HighAnnulus B15OneDeepOuter B15OneDeepFinite
open B15OneDeepGeometry BoundarySourceRealization
noncomputable section
set_option maxHeartbeats 400000

attribute [local irreducible] OneDeepGraph.family B15ElevenSupportData.table
  B15OneDeepData.Eleven.clauses
variable {R : ℝ} (C : ActualCompetitor R)

theorem excluded (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=0) : False := by
  obtain ⟨i,r,hi⟩ := B15HighOrderedClassification.eleven_relabel C hB hk ha
  let w : B15HighAnnulus.Word 11 := B15ElevenSupportData.table.word 3 i
  let D : ActualBoundaryDiagram C (B15HighAnnulus.support w) :=
    { owner_count:=hB,shell_count:=hk,
      relabel:=toBoundary (by decide) (by decide) (by decide) r,support_binding:=hi }
  let X := C.originLabel
  let v := vertex D X
  have hformat : elevenFormat w=true := B15SingleEleven.Formats.each i
  obtain ⟨s,hs,hF⟩ := eleven_actual D r rfl ha hformat v
    (vertex_owner D X) (vertex_shell D (by decide) X)
  let F := outerFaces w s∪ownerEdges
  have hF' : FacesRealized C v F := add_owner_edges D X hF
  let G := OneDeepGraph.actual D hdeep
  have hG : G∈OneDeepGraph.family 11 (by decide) :=
    OneDeepGraph.actual_mem D hdeep (by decide) OneDeepCentralReindex.checked_eleven
  have hnecessary : admissible w F G=true :=
    admissible_actual D r rfl (by decide) X hdeep (by omega) F hF'
  obtain ⟨j,hj⟩ := B15SingleEleven.covered i s hs G hG hnecessary
  exact clause_excluded D r rfl (by decide) (by decide) X
    (fun h => False.elim (by omega)) hdeep F hF' (B15OneDeepData.Eleven.clauses j)
    (B15SingleEleven.clauses_checked j) hj

end
end DiskCovering.N27.Classification.B15ElevenOneDeepComplete

namespace DiskCovering.N27.Classification.ActualCompetitor
noncomputable section
theorem fifteen_eleven_oneDeep_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=0) : False :=
  B15ElevenOneDeepComplete.excluded C hB hk hdeep ha
end
end DiskCovering.N27.Classification.ActualCompetitor
