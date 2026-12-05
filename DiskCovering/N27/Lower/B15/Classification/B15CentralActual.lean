module

public import DiskCovering.N27.Lower.B15.Classification.B15OuterFan
meta import DiskCovering.N27.Lower.B15.Classification.B15OuterFan

@[expose] public section


/-! Completeness of the actual thirteen-face central patch.  Every
shell/deep and deep/deep incidence is transported from the entire actual
face family.  Clique closure is essential: three detours with no central
triangle satisfy some abstract degree equations but are not actual
Voronoi faces, and are rejected here by the actual clique theorem. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B15LayerData B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

def bridgeMembership (j : Fin 9) (p : Fin 3) : Bool :=
  decide (B15FaceTemplates.bridge j p∈E.actualFaces)
def centralMembership : Bool := decide (B15FaceTemplates.central∈E.actualFaces)
def centralFaces : Finset (Finset (Fin 12)) :=
  B15CentralGrammar.faces E.state E.bridgeMembership E.centralMembership

theorem central_image : E.centralFaces.image B15FaceTemplates.embed=
    (B15FaceTemplates.coreCandidates E.state).filter (fun f => f∈E.actualFaces) := by
  have hi :
      (Finset.univ.image (B15CentralGrammar.innerFace E.state)).image B15FaceTemplates.embed=
        Finset.univ.image (B15FaceTemplates.inner E.state) := by
    rw [Finset.image_image]
    exact congrArg (fun f : Fin 9 → Finset (Fin 27) => Finset.univ.image f)
      (funext (B15FaceTemplates.embed_inner E.state))
  have hib : (Finset.univ.image (B15FaceTemplates.inner E.state)).filter
      (fun f => f∈E.actualFaces)=Finset.univ.image (B15FaceTemplates.inner E.state) := by
    apply Finset.filter_eq_self.mpr
    intro f hf
    exact E.known_subset_actualFaces (Finset.mem_union.mpr (Or.inr hf))
  have hb :
      ((Finset.univ.filter (fun jp : Fin 9 × Fin 3 => E.bridgeMembership jp.1 jp.2=true)).image
        (fun jp => B15CentralGrammar.bridgeFace jp.1 jp.2)).image B15FaceTemplates.embed=
      (Finset.univ.image (fun jp : Fin 9 × Fin 3 => B15FaceTemplates.bridge jp.1 jp.2)).filter
        (fun f => f∈E.actualFaces) := by
    rw [Finset.image_image,Finset.filter_image]
    have he : (B15FaceTemplates.embed ∘
        fun jp : Fin 9 × Fin 3 => B15CentralGrammar.bridgeFace jp.1 jp.2) =
        (fun jp => B15FaceTemplates.bridge jp.1 jp.2) :=
      funext (fun jp => B15FaceTemplates.embed_bridge jp.1 jp.2)
    rw [he]
    simp only [bridgeMembership,decide_eq_true_eq]
  have hc :
      (if E.centralMembership then
        {B15CentralGrammar.triangle (B15CentralGrammar.deep 0)
          (B15CentralGrammar.deep 1) (B15CentralGrammar.deep 2)} else ∅ : Finset (Finset (Fin 12))).image B15FaceTemplates.embed=
        ({B15FaceTemplates.central} : Finset (Finset (Fin 27))).filter (fun f => f∈E.actualFaces) := by
    by_cases h : B15FaceTemplates.central∈E.actualFaces <;>
      simp [centralMembership,h,B15FaceTemplates.embed_central,Finset.filter_singleton]
  unfold centralFaces B15CentralGrammar.faces B15FaceTemplates.coreCandidates
  rw [Finset.image_union,Finset.image_union,hi,hb,hc,
    Finset.filter_union,Finset.filter_union,hib]

theorem actual_block_filter :
    E.actualFaces.filter B15FaceTemplates.inBlock=E.centralFaces.image B15FaceTemplates.embed := by
  rw [E.actual_filter,B15FaceTemplates.block_filter]
  exact E.central_image.symm

theorem central_incidence (a : Fin 12) (d : Fin 3) :
    B15CentralGrammar.incidence E.centralFaces a (B15CentralGrammar.deep d)=
      incidence E.actualFaces (B15FaceTemplates.block a) (deepLabel d) := by
  have hf : E.actualFaces.filter
      (fun f => B15FaceTemplates.block a∈f ∧ deepLabel d∈f)=
      (E.actualFaces.filter B15FaceTemplates.inBlock).filter
        (fun f => B15FaceTemplates.block a∈f ∧ deepLabel d∈f) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1,B15FaceTemplates.deep_face_inBlock E.state d f
        (E.actualFaces_subset_templates h.1) h.2.2⟩,h.2⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  change (E.centralFaces.filter (fun f => a ∈ f ∧ B15CentralGrammar.deep d ∈ f)).card =
    (E.actualFaces.filter (fun f => B15FaceTemplates.block a ∈ f ∧ deepLabel d ∈ f)).card
  rw [hf,E.actual_block_filter,Finset.filter_image,
    Finset.card_image_of_injective _ B15FaceTemplates.embed_injective]
  congr 1
  ext f
  have deep_eq : B15FaceTemplates.block (B15CentralGrammar.deep d) = deepLabel d :=
    B15FaceTemplates.block_deep d
  rw [← deep_eq]
  simp only [Finset.mem_filter,B15FaceTemplates.mem_embed]

theorem central_local_valid (j : Fin 9) :
    B15CentralGrammar.LocalValid (colors E.state (prev j)) (colors E.state j)
      (E.bridgeMembership j) := by
  intro d
  have hne : shellLabel j≠deepLabel d := by
    intro h
    have hv := congrArg Fin.val h
    change 15+j.val=24+d.val at hv
    have hj := j.isLt
    omega
  have h := E.incidence_zero_or_two (shellLabel j) (deepLabel d) hne
    (by simpa only [E.vertex_shell] using E.shell_nonowner j)
  have hi := E.central_incidence (B15CentralGrammar.shell j) d
  change B15CentralGrammar.incidence E.centralFaces
    (B15CentralGrammar.shell j) (B15CentralGrammar.deep d) =
      incidence E.actualFaces (shellLabel j) (deepLabel d) at hi
  rw [← hi] at h
  simpa only [centralFaces,B15CentralGrammar.local_incidence] using h

theorem central_deep_valid :
    B15CentralGrammar.DeepValid E.state E.bridgeMembership E.centralMembership := by
  have hn (p : Fin 3) : (B15CentralGrammar.pairs p).1≠(B15CentralGrammar.pairs p).2 := by
    have h : ∀ p : Fin 3, (B15CentralGrammar.pairs p).1≠(B15CentralGrammar.pairs p).2 := by
      native_decide
    exact h p
  have hne (p : Fin 3) : deepLabel (B15CentralGrammar.pairs p).1≠
      deepLabel (B15CentralGrammar.pairs p).2 := by
    intro he
    have hv := congrArg Fin.val he
    exact hn p (Fin.ext (by simpa [deepLabel] using hv))
  have hi (p : Fin 3) :
      B15CentralGrammar.incidence E.centralFaces
        (B15CentralGrammar.deep (B15CentralGrammar.pairs p).1)
        (B15CentralGrammar.deep (B15CentralGrammar.pairs p).2)=
      incidence E.actualFaces (deepLabel (B15CentralGrammar.pairs p).1)
        (deepLabel (B15CentralGrammar.pairs p).2) := by
    have eqv := E.central_incidence
      (B15CentralGrammar.deep (B15CentralGrammar.pairs p).1) (B15CentralGrammar.pairs p).2
    have deep_eq : B15FaceTemplates.block
        (B15CentralGrammar.deep (B15CentralGrammar.pairs p).1) =
        deepLabel (B15CentralGrammar.pairs p).1 :=
      B15FaceTemplates.block_deep _
    rwa [deep_eq] at eqv
  constructor
  · intro p
    have h := E.incidence_zero_or_two _ _ (hne p)
      (by simpa only [E.vertex_deep] using E.deep_nonowner (B15CentralGrammar.pairs p).1)
    rw [← hi p] at h
    exact h
  · intro hpositive
    have hadj (p : Fin 3) : VoronoiAdjacent C.centers
        (E.vertex (deepLabel (B15CentralGrammar.pairs p).1))
        (E.vertex (deepLabel (B15CentralGrammar.pairs p).2)) := by
      apply E.actualFaces_pos_incidence_adj _ _ (hne p)
      rw [← hi p]
      exact hpositive p
    have h01 := hadj 0
    have h02 := hadj 1
    have h12 := hadj 2
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 0)) (E.vertex (deepLabel 1)) at h01
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 0)) (E.vertex (deepLabel 2)) at h02
    change VoronoiAdjacent C.centers (E.vertex (deepLabel 1)) (E.vertex (deepLabel 2)) at h12
    have hf : B15FaceTemplates.central∈E.actualFaces :=
      E.actualFaces_triangle h01 h12 (voronoiDualGraph_symmetric C.centers h02)
    simpa only [centralMembership,decide_eq_true_eq] using hf

/-- Each of the actual central faces is one of the original 80 complete
thirteen-face sets, in its original common three-deep label map. -/
theorem central_complete : ∃ c : Fin 80, coreState c=E.state ∧
    (B15CentralGrammar.coreFaceSet c).image B15FaceTemplates.embed⊆E.actualFaces := by
  obtain ⟨k,hk⟩ := B15CentralGrammar.central_complete E.state E.bridgeMembership E.centralMembership
    E.central_local_valid E.central_deep_valid
  refine ⟨coreChoice E.state k,coreChoice_state E.state k,?_⟩
  intro f hf
  have hface : f∈E.centralFaces.image B15FaceTemplates.embed := by
    change f∈(B15CentralGrammar.faces E.state E.bridgeMembership E.centralMembership).image _
    rw [hk]
    exact hf
  rw [E.central_image] at hface
  exact (Finset.mem_filter.mp hface).2



end ColoredNineShellDiagram
end
end DiskCovering.N27.Classification
