module

public import DiskCovering.N27.Lower.B15.CentralActual
meta import DiskCovering.N27.Lower.B15.CentralActual
public import DiskCovering.N27.Lower.B15.CentralArea
meta import DiskCovering.N27.Lower.B15.CentralArea
public import DiskCovering.N27.Lower.B15.Elimination.Bundle02
meta import DiskCovering.N27.Lower.B15.Elimination.Bundle02
public import DiskCovering.N27.Lower.Candidate.Bundle02
meta import DiskCovering.N27.Lower.Candidate.Bundle02

@[expose] public section


/-!
Actual B15, nine-shell completion.  The raw support census constructs the
one global dihedral labeling.  Chord and shared-deep exclusions, actual
link connectivity, the disk budget, all outer fan faces, and the complete
central incidence calculation then leave exactly the retained graph.
The same physical map supplies all 37 actual faces and the 93-rod lower
bound.  No graph classification or transportation hypothesis remains.
-/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open Root (radius)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

theorem core_realized (c : Fin 80)
    (hc : (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.coreFaceSet c).image DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.embed⊆E.actualFaces) :
    FacesRealized C E.vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.core c) := by
  intro f hf
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
  have hqactual : DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.embed q∈E.actualFaces :=
    hc (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  obtain ⟨g,hg⟩ := E.actualFace_exists hqactual
  apply face_of_actual C E.vertex _ g
  intro a ha
  obtain ⟨v,hv,hva⟩ := Finset.mem_image.mp ha
  have he : a=DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.block v := Fin.ext hva.symm
  rw [he,hg]
  exact Finset.mem_image.mpr ⟨DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.block v,
    (DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.mem_embed v q).mpr hv,rfl⟩

theorem fullCore_realized (c : Fin 80) (hs : coreState c=E.state)
    (hc : (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.coreFaceSet c).image DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates.embed⊆E.actualFaces) :
    FacesRealized C E.vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore c) := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hc'
  · rcases Finset.mem_union.mp hf with ho | hfan
    · rw [hs] at ho
      exact E.support_realized f ho
    · rw [hs] at hfan
      exact E.fan_realized f hfan
  · exact E.core_realized c hc f hc'

/-- The 79 alternative full central graphs are excluded on their actual
common labels. The remaining natural-label face set is exactly the
maintained candidate's 37-face data. -/
theorem survivor_realized : FacesRealized C E.vertex DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.survivor := by
  obtain ⟨c,hs,hc⟩ := E.central_complete
  have hfull := E.fullCore_realized c hs hc
  have howner (j : Fin 15) : E.vertex (ownerLabel j) =
      DiskCovering.N27.Lower.Candidate.actualOwner C E.base.count (Elimination.Residual.B15SupportRelabel.owner E.base.relabel j) := by
    rw [E.vertex_owner]
    exact E.base.owner_binding j
  have he : c = 79 := DiskCovering.N27.Lower.B15.Classification.B15CentralArea.eq_survivor C E.base.relabel E.base.count E.vertex
    E.vertex_injective howner (fun i _ _ h =>
      DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.excluded C E.base.count (coreSource i) E.base.relabel E.vertex howner
        ((DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.core_binding i).symm ▸ h)) c hfull
  simpa only [he, DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.survivor_binding] using hfull

theorem survivor_faces (f : Fin 37) :
    ∃ g : C.Face, ∀ j : Fin 3, E.vertex (Candidate.SurvivorData.faces f j)∈g.val := by
  let q : Finset ℕ := Finset.univ.image
    (fun j : Fin 3 => (Candidate.SurvivorData.faces f j).val)
  have hq : q∈DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.survivor := Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  have hd : Function.Injective (Candidate.SurvivorData.faces f) := by
    have h : ∀ f : Fin 37, Function.Injective (Candidate.SurvivorData.faces f) := by native_decide
    exact h f
  exact B15SourceRealization.FaceRealized.actual_triangle C (Candidate.SurvivorData.faces f)
    (E.survivor_realized q hq) (E.vertex_injective.comp hd)

end ColoredNineShellDiagram

namespace ColoredNineShellDiagram
variable {C : ActualCompetitor radius} (E : ColoredNineShellDiagram C)

def survivorIncidence : DiskCovering.N27.Lower.Candidate.FramedSurvivorIncidence C E.base.relabel where
  owner_count := E.base.count
  center := E.vertex
  owner_binding := by
    intro i
    change E.vertex (ownerLabel i)=
      Residual.CompetitorGeometry.owner C E.base.count (Elimination.Residual.B15SupportRelabel.owner E.base.relabel i)
    rw [E.vertex_owner]
    exact E.base.owner_binding i
  face := fun f => Classical.choose (E.survivor_faces f)
  face_binding := fun f j => Classical.choose_spec (E.survivor_faces f) j

theorem excluded (E : ColoredNineShellDiagram C) : False := E.survivorIncidence.excluded
end ColoredNineShellDiagram

/-- The entire B15, nine-shell parent is closed from the actual strict
competitor and the two original partition cardinalities alone. -/
theorem b15_nine_excluded (C : ActualCompetitor radius)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=9) : False := by
  obtain ⟨i,r,hr⟩ := Elimination.Residual.B15SupportClassification.actual_survivor C hB hk
  let D : ActualNineShellDiagram C := {
    owner_count := hB
    shell_count := hk
    word := i
    relabel := r
    support_binding := hr
  }
  obtain ⟨E,_hE⟩ := D.exists_colored
  exact E.excluded


end
end DiskCovering.N27.Lower.B15.Classification
