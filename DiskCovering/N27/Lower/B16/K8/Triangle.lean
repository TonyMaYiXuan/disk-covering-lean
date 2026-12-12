module

public import DiskCovering.N27.Lower.B16.K8.CentralActual

@[expose] public section

/-! The complete actual 32 central patches are consumed on their one
shared three-deep label map. The 24 path patches use the maintained
ordinary certificates; the other eight are the same triangle under
checked complete permutations of the original physical labels. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open Elimination.Residual DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)

theorem core_realized (c : Fin 32)
    (hc : (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.coreFaceSet c).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed⊆E.actualFaces) :
    FacesRealized C E.vertex (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.core c) := by
  have he : DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.core c=
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.coreFaceSet c).image (fun f => f.image (fun v => 16+v.val)) := by
    unfold DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.core DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.coreFaceSet
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    change _ =
      (Finset.univ.image (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.coreFaces c j)).image (fun v : Fin 11 => 16+v.val)
    rw [Finset.image_image]
    rfl
  rw [he]
  intro f hf
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
  have hqactual : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed q∈E.actualFaces :=
    hc (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  obtain ⟨g,hg⟩ := E.actualFace_exists hqactual
  apply face_of_actual C E.vertex _ g
  intro a ha
  obtain ⟨v,hv,hva⟩ := Finset.mem_image.mp ha
  have he : a=DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block v := Fin.ext hva.symm
  rw [he,hg]
  exact Finset.mem_image.mpr ⟨DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block v,
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.mem_embed v q).mpr hv,rfl⟩

theorem triangle_realized : ∃ i : Fin 8,
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.coreFaceSet (triangleCore i)).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed⊆
      E.actualFaces := by
  obtain ⟨c,_hs,hc⟩ := E.central_complete
  rcases cores_complete c with ⟨i,hi⟩ | ⟨i,hi⟩
  · apply False.elim
    apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.excluded C E.base.count (pathSource i) E.base.relabel E.vertex
    · intro j
      rw [E.vertex_owner]
      exact E.base.owner_binding j
    · change FacesRealized C E.vertex (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.source (pathSource i))
      rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.path_binding,hi]
      intro f hf
      rcases Finset.mem_union.mp hf with hs | hd
      · exact E.support_realized f hs
      · exact E.core_realized c hc f hd
  · exact ⟨i,by simpa only [hi] using hc⟩

end ColoredEightDiagram

structure TriangularEightDiagram {R : ℝ} (C : ActualCompetitor R) where
  base : ColoredEightDiagram C
  triangle : Fin 8
  core_faces : (B16EightCentralGrammar.coreFaceSet (triangleCore triangle)).image
    B16EightFaceTemplates.embed⊆base.actualFaces

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)
theorem exists_triangular : ∃ T : TriangularEightDiagram C,T.base=E := by
  obtain ⟨i,hi⟩ := E.triangle_realized
  exact ⟨⟨E,i,hi⟩,rfl⟩
end ColoredEightDiagram

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

theorem core_realized : FacesRealized C T.base.vertex
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.core (triangleCore T.triangle)) := T.base.core_realized _ T.core_faces

theorem no_owner_ear (i : Fin 16) (hi : i.val%2=1) (f : C.Face)
    (hf : f.val={T.base.base.owner (ownerPrev i),T.base.base.owner i,T.base.base.owner (ownerNext i)}) :
    False := by
  obtain ⟨e,hec,hei⟩ := ears_complete T.triangle i hi
  apply DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.excluded C T.base.base.count (earSource e)
    T.base.base.relabel T.base.vertex
  · intro j
    rw [T.base.vertex_owner]
    exact T.base.base.owner_binding j
  · change FacesRealized C T.base.vertex (DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.source (earSource e))
    rw [DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.ear_binding,hec,hei]
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hq with hs | hc
      · exact T.base.support_realized q hs
      · exact T.core_realized q hc
    · have hq' : q={(ownerPrev i).val,i.val,(ownerNext i).val} := by simpa using hq
      subst q
      apply face_of_actual C T.base.vertex _ f
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · have he : a=DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel (ownerPrev i) := Fin.ext ha
        rw [he,T.base.vertex_owner,hf]; simp
      · have he : a=DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel i := Fin.ext ha
        rw [he,T.base.vertex_owner,hf]; simp
      · have he : a=DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization.ownerLabel (ownerNext i) := Fin.ext ha
        rw [he,T.base.vertex_owner,hf]; simp

end TriangularEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification
