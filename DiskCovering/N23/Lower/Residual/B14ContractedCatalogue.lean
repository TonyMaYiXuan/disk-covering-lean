module

public import DiskCovering.N23.Lower.Residual.ContractedRootCut
public import DiskCovering.N23.Lower.Classification.EarAdjacentBudget
meta import DiskCovering.N23.Lower.Residual.ContractedRootCut
meta import DiskCovering.N23.Lower.Classification.EarAdjacentBudget

@[expose] public section

/-! The actual adjacent double-deep contraction belongs to the complete
120-disk one-root catalogue. The root-face count is an exact original-star
identity, so neither a prescribed root fan nor a planar-catalogue premise
is introduced. -/
namespace DiskCovering.N23.Lower.Residual.B14DoubleCore

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

namespace Data
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D)

private theorem root_image : ∀ s : Finset (Fin 9),
    (7 : Fin 8)∈s.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse ↔ (7 : Fin 9)∈s ∨ 8∈s := by
  native_decide

theorem root_mem_contracted (f : P.ContractedFace) :
    Candidate.CentralCatalogue.root∈(P.contractedTri f).vertices ↔
      P.x∈f.val.val.val ∨ P.y∈f.val.val.val := by
  rw [P.contractedTri_vertices]
  change (7 : Fin 8)∈(P.faceLabels f.val.val).image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse ↔ _
  rw [root_image]
  simp only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]

def exclusiveDeepFaces : Finset D.Face:=
  (D.starFaces P.x∪D.starFaces P.y)\(D.starFaces P.x∩D.starFaces P.y)

theorem exclusiveDeepFaces_card : P.exclusiveDeepFaces.card+4=D.degree P.x+D.degree P.y := by
  have hu:=Finset.card_union_add_card_inter (D.starFaces P.x) (D.starFaces P.y)
  rw [D.starFaces_card (D.centralDeep_inner P.x_deep),
    D.starFaces_card (D.centralDeep_inner P.y_deep),P.shared_faces_two] at hu
  have hs : D.starFaces P.x∩D.starFaces P.y⊆D.starFaces P.x∪D.starFaces P.y:=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have hd:=Finset.card_sdiff_add_card_eq_card hs
  rw [P.shared_faces_two] at hd
  change P.exclusiveDeepFaces.card+2=(D.starFaces P.x∪D.starFaces P.y).card at hd
  omega

def originalLabel (f : P.ContractedFace) : D.Face:=f.val.val

theorem originalLabel_injective : Function.Injective P.originalLabel := by
  intro f g h
  exact Subtype.ext (Subtype.ext h)

theorem rootFaces_image : (DiskCovering.N23.Lower.Residual.ContractedRootCut.rootFaces P.cutData).image P.originalLabel=
    P.exclusiveDeepFaces := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    have hgRoot:=(P.root_mem_contracted g).mp (Finset.mem_filter.mp hg).2
    have hgRet:=(Finset.mem_filter.mp g.property).2
    refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp hgRet).2⟩
    rcases hgRoot with hx | hy
    · exact Finset.mem_union_left _ (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hx)
    · exact Finset.mem_union_right _ (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hy)
  · intro hf
    obtain ⟨hfUnion,hfNot⟩:=Finset.mem_sdiff.mp hf
    have hfC : f∈D.centralFaces := by
      rcases Finset.mem_union.mp hfUnion with hx | hy
      · exact D.deep_star_central P.x_deep hx
      · exact D.deep_star_central P.y_deep hy
    have hfRet : f∈P.retained:=Finset.mem_sdiff.mpr ⟨hfC,hfNot⟩
    let g : P.ContractedFace:=⟨⟨f,hfC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfRet⟩⟩
    refine Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    apply (P.root_mem_contracted g).mpr
    rcases Finset.mem_union.mp hfUnion with hx | hy
    · exact Or.inl (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hx)
    · exact Or.inr (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hy)

theorem root_face_count : (DiskCovering.N23.Lower.Residual.ContractedRootCut.rootFaces P.cutData).card+4=
    D.degree P.x+D.degree P.y := by
  have hh:=congrArg Finset.card P.rootFaces_image
  rw [Finset.card_image_of_injective _ P.originalLabel_injective] at hh
  rw [hh]
  exact P.exclusiveDeepFaces_card

theorem root_faces_four : 4≤(DiskCovering.N23.Lower.Residual.ContractedRootCut.rootFaces P.cutData).card := by
  have hx:=D.interior_degree_four P.x (D.centralDeep_inner P.x_deep)
  have hy:=D.interior_degree_four P.y (D.centralDeep_inner P.y_deep)
  have hc:=P.root_face_count
  change 4≤D.degree P.x at hx
  change 4≤D.degree P.y at hy
  omega

/-- The complete actual one-root contraction lies in the existing small
Catalan catalogue. No extra drawing, root-face or topology premise. -/
theorem contracted_mem_catalogue : P.cutData.faces∈Candidate.CentralCatalogue.catalogue :=
  DiskCovering.N23.Lower.Residual.ContractedRootCut.mem_catalogue P.cutData P.root_faces_four

end Data

/-- The real origin-star capacity theorem supplies the adjacent deep
pair, so adjacency is not an unproved assumption of the B14 branch. -/
theorem data_exists (D : StrictVoronoiCover) (hB : D.B=14)
    (hs : D.centralShell.card=7) (hz : D.centralDeep.card=2) : Nonempty (Data D) := by
  obtain ⟨x,hx,y,hy,hxy⟩:=Classification.StrictVoronoiCover.OriginEarStar.b14_seven_deep_edge_exists D hB hs
  exact ⟨⟨D.centralBoundary_size.trans hs,hz,x,y,hx,hy,hxy⟩⟩

theorem actual_contracted_catalogue (D : StrictVoronoiCover) (hB : D.B=14)
    (hs : D.centralShell.card=7) (hz : D.centralDeep.card=2) :
    ∃ P : Data D,P.cutData.faces∈Candidate.CentralCatalogue.catalogue := by
  obtain ⟨P⟩:=data_exists D hB hs hz
  exact ⟨P,P.contracted_mem_catalogue⟩

end
end DiskCovering.N23.Lower.Residual.B14DoubleCore
