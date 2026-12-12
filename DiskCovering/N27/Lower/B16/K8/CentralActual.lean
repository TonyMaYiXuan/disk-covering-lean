module

public import DiskCovering.N27.Lower.B16.K8.Bundle00
meta import DiskCovering.N27.Lower.B16.K8.Bundle00

@[expose] public section


/-! Completeness of the actual twelve-face central patch.  Every
shell/deep and deep/deep incidence is transported from the entire actual
face family.  Clique closure is essential: three detours with no central
triangle satisfy some abstract degree equations but are not actual
Voronoi faces, and are rejected here by the actual clique theorem. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open Elimination.Residual DiskCovering.N27.Lower.Residual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredEightDiagram C)

def bridgeMembership (j : Fin 8) (p : Fin 3) : Bool :=
  decide (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.bridge j p∈E.actualFaces)
def centralMembership : Bool := decide (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.central∈E.actualFaces)
def centralFaces : Finset (Finset (Fin 11)) :=
  DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.faces E.state E.bridgeMembership E.centralMembership

theorem central_image : E.centralFaces.image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed=
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.coreCandidates E.state).filter (fun f => f∈E.actualFaces) := by
  have hi :
      (Finset.univ.image (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.innerFace E.state)).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed=
        Finset.univ.image (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inner E.state) := by
    rw [Finset.image_image]
    exact congrArg (fun f : Fin 8 → Finset (Fin 27) => Finset.univ.image f)
      (funext (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed_inner E.state))
  have hib : (Finset.univ.image (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inner E.state)).filter
      (fun f => f∈E.actualFaces)=Finset.univ.image (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inner E.state) := by
    apply Finset.filter_eq_self.mpr
    intro f hf
    exact E.known_subset_actualFaces (Finset.mem_union.mpr (Or.inr hf))
  have hb :
      ((Finset.univ.filter (fun jp : Fin 8 × Fin 3 => E.bridgeMembership jp.1 jp.2=true)).image
        (fun jp => DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.bridgeFace jp.1 jp.2)).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed=
      (Finset.univ.image (fun jp : Fin 8 × Fin 3 => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.bridge jp.1 jp.2)).filter
        (fun f => f∈E.actualFaces) := by
    rw [Finset.image_image,Finset.filter_image]
    have he : (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed ∘
        fun jp : Fin 8 × Fin 3 => DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.bridgeFace jp.1 jp.2) =
        (fun jp => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.bridge jp.1 jp.2) :=
      funext (fun jp => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed_bridge jp.1 jp.2)
    rw [he]
    simp only [bridgeMembership,decide_eq_true_eq]
  have hc :
      (if E.centralMembership then
        {DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.triangle (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 0)
          (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 1) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep 2)} else ∅ : Finset (Finset (Fin 11))).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed=
        ({DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.central} : Finset (Finset (Fin 27))).filter (fun f => f∈E.actualFaces) := by
    by_cases h : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.central∈E.actualFaces <;>
      simp [centralMembership,h,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed_central,Finset.filter_singleton]
  unfold centralFaces DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.faces DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.coreCandidates
  rw [Finset.image_union,Finset.image_union,hi,hb,hc,
    Finset.filter_union,Finset.filter_union,hib]

theorem actual_block_filter :
    E.actualFaces.filter DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inBlock=E.centralFaces.image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed := by
  rw [E.actual_block_filter_candidates]
  exact E.central_image.symm

theorem central_incidence (a : Fin 11) (d : Fin 3) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.incidence E.centralFaces a (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep d)=
      incidence E.actualFaces (DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block a) (deepLabel d) := by
  have hf : E.actualFaces.filter
      (fun f => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block a∈f ∧ deepLabel d∈f)=
      (E.actualFaces.filter DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.inBlock).filter
        (fun f => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block a∈f ∧ deepLabel d∈f) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1,E.actual_deep_face_inBlock h.1 d h.2.2⟩,h.2⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  change (E.centralFaces.filter (fun f => a ∈ f ∧ DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep d ∈ f)).card =
    (E.actualFaces.filter (fun f => DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block a ∈ f ∧ deepLabel d ∈ f)).card
  rw [hf,E.actual_block_filter,Finset.filter_image,
    Finset.card_image_of_injective _ DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed_injective]
  congr 1
  ext f
  have deep_eq : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep d) = deepLabel d :=
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block_deep d
  rw [← deep_eq]
  simp only [Finset.mem_filter,DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.mem_embed]

theorem central_local_valid (j : Fin 8) :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.LocalValid (colors E.state (prev j)) (colors E.state j)
      (E.bridgeMembership j) := by
  intro d
  have hne : shellLabel j≠deepLabel d := by
    intro h
    have hv := congrArg Fin.val h
    change 16+j.val=24+d.val at hv
    have hj := j.isLt
    omega
  have h := E.incidence_zero_or_two (shellLabel j) (deepLabel d) hne
    (by simpa only [E.vertex_shell] using E.shell_nonowner j)
  have hi := E.central_incidence (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.shell j) d
  change DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.incidence E.centralFaces
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.shell j) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep d) =
      incidence E.actualFaces (shellLabel j) (deepLabel d) at hi
  rw [← hi] at h
  simpa only [centralFaces,DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.local_incidence] using h

theorem central_deep_valid :
    DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.DeepValid E.state E.bridgeMembership E.centralMembership := by
  have hn (p : Fin 3) : (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1≠(DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2 := by
    have h : ∀ p : Fin 3, (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1≠(DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2 := by
      native_decide
    exact h p
  have hne (p : Fin 3) : deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1≠
      deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2 := by
    intro he
    have hv := congrArg Fin.val he
    exact hn p (Fin.ext (by simpa [deepLabel] using hv))
  have hi (p : Fin 3) :
      DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.incidence E.centralFaces
        (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1)
        (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2)=
      incidence E.actualFaces (deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1)
        (deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2) := by
    have eqv := E.central_incidence
      (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2
    have deep_eq : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block
        (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.deep (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1) =
        deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1 :=
      DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.block_deep _
    rwa [deep_eq] at eqv
  constructor
  · intro p
    have h := E.incidence_zero_or_two _ _ (hne p)
      (by simpa only [E.vertex_deep] using E.deep_nonowner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1)
    rw [← hi p] at h
    exact h
  · intro hpositive
    have hadj (p : Fin 3) : VoronoiAdjacent C.centers
        (E.vertex (deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).1))
        (E.vertex (deepLabel (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.pairs p).2)) := by
      apply E.actualFaces_pos_incidence_adj _ _ (hne p)
      rw [← hi p]
      exact hpositive p
    have h01 := hadj 0
    have h02 := hadj 1
    have h12 := hadj 2
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 0)) (E.vertex (deepLabel 1)) at h01
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 0)) (E.vertex (deepLabel 2)) at h02
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 1)) (E.vertex (deepLabel 2)) at h12
    have hf : DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.central∈E.actualFaces :=
      E.actualFaces_triangle h01 h12 (voronoiDualGraph_symmetric C.centers h02)
    simpa only [centralMembership,decide_eq_true_eq] using hf

/-- Each of the actual central faces is one of the complete 32
twelve-face sets, in its original common three-deep label map. -/
theorem central_complete : ∃ c : Fin 32, coreState c=E.state ∧
    (DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.coreFaceSet c).image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed⊆E.actualFaces := by
  obtain ⟨k,hk⟩ := DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.central_complete E.state E.bridgeMembership E.centralMembership
    E.central_local_valid E.central_deep_valid
  refine ⟨coreChoice E.state k,coreChoice_state E.state k,?_⟩
  intro f hf
  have hface : f∈E.centralFaces.image DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates.embed := by
    change f∈(DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar.faces E.state E.bridgeMembership E.centralMembership).image _
    rw [hk]
    exact hf
  rw [E.central_image] at hface
  exact (Finset.mem_filter.mp hface).2



end ColoredEightDiagram
end
end DiskCovering.N27.Lower.B16.K8.Classification
