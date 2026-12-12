module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle01
public import DiskCovering.N27.Lower.B15.OneDeep.Geometry
public import DiskCovering.N27.Lower.B15.K11.Single.Sound

@[expose] public section

/-! The entire (15,11,1,0) parent is excluded from the actual competitor.
Its original shell supports select one complete ordered word, its real
global ear selects one full annulus, and its complete one-deep complex
selects a finite source clause.  Every label uses the same injective
27-site map throughout all three selections. -/

namespace DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenOneDeepComplete
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus OneDeep.Classification.B15OneDeepOuter OneDeep.Classification.B15OneDeepFinite
open OneDeep.Classification.B15OneDeepGeometry DiskCovering.N27.Lower.Classification.BoundarySourceRealization
noncomputable section
set_option maxHeartbeats 400000

attribute [local irreducible] DiskCovering.N27.Lower.Classification.OneDeepGraph.family DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table
  OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses
variable {R : ℝ} (C : ActualCompetitor R)

theorem excluded (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=0) : False := by
  obtain ⟨i,r,hi⟩ := DiskCovering.N27.Lower.B15.Classification.B15HighOrderedClassification.eleven_relabel C hB hk ha
  let w : DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.Word 11 := DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3 i
  let D : ActualBoundaryDiagram C (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w) :=
    { owner_count:=hB,shell_count:=hk,
      relabel:=toBoundary (by decide) (by decide) (by decide) r,support_binding:=hi }
  let X := C.originLabel
  let v := vertex D X
  have hformat : elevenFormat w=true := Single.Classification.B15SingleEleven.Formats.each i
  obtain ⟨s,hs,hF⟩ := eleven_actual D r rfl ha hformat v
    (vertex_owner D X) (vertex_shell D (by decide) X)
  let F := outerFaces w s∪ownerEdges
  have hF' : FacesRealized C v F := add_owner_edges D X hF
  let G := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep
  have hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 11 (by decide) :=
    DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_mem D hdeep (by decide) DiskCovering.N27.Lower.Classification.OneDeepCentralReindex.checked_eleven
  have hnecessary : admissible w F G=true :=
    admissible_actual D r rfl (by decide) X hdeep (by omega) F hF'
  obtain ⟨j,hj⟩ := Single.Classification.B15SingleEleven.covered i s hs G hG hnecessary
  exact clause_excluded D r rfl (by decide) (by decide) X
    (fun h => False.elim (by omega)) hdeep F hF' (OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses j)
    (Single.Classification.B15SingleEleven.clauses_checked j) hj

end
end DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenOneDeepComplete

namespace DiskCovering.N27.Lower.B15.K11.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (blockDeep interfaceShell outsideBlock owners)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
noncomputable section
theorem fifteen_eleven_oneDeep_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (hdeep : C.blockDeep.card=1) (ha : C.outsideBlock.card=0) : False :=
  DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenOneDeepComplete.excluded C hB hk hdeep ha
end
end DiskCovering.N27.Lower.B15.K11.Classification.ActualCompetitor
