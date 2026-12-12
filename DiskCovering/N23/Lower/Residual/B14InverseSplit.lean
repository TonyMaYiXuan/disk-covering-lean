module

public import DiskCovering.N23.Lower.Residual.B14ContractedCatalogue
public import DiskCovering.N23.Lower.Residual.B14CentralCatalogue
meta import DiskCovering.N23.Lower.Residual.B14ContractedCatalogue
meta import DiskCovering.N23.Lower.Residual.B14CentralCatalogue

@[expose] public section

/-! Recover the two original deep labels from the contracted disk.
The Boolean colour of a surviving root face is whether its unique
original preimage contains X. It is not a freely chosen graph colouring.
Common neighbors of the actual XY edge are exactly the two colour-change
vertices; each deep degree is at least four, giving at least two faces of
each colour. -/
namespace DiskCovering.N23.Lower.Residual.B14DoubleCore.Data

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D)

def contractedDisk : Candidate.CentralCatalogue.Disk:=P.cutData.faces

theorem contractedDisk_mem : P.contractedDisk∈Candidate.CentralCatalogue.catalogue:=
  P.contracted_mem_catalogue

theorem mem_contractedDisk (t : Finset (Fin 8)) : t∈P.contractedDisk ↔
    ∃ f : P.ContractedFace,(P.contractedTri f).vertices=t := by
  simp only [contractedDisk,Candidate.CentralCut.Data.faces,Finset.mem_image,
    Finset.mem_univ,true_and]
  rfl

def originalOf (t : Finset (Fin 8)) (ht : t∈P.contractedDisk) : P.ContractedFace:=
  Classical.choose ((P.mem_contractedDisk t).mp ht)

theorem originalOf_spec (t : Finset (Fin 8)) (ht : t∈P.contractedDisk) :
    (P.contractedTri (P.originalOf t ht)).vertices=t:=
  Classical.choose_spec ((P.mem_contractedDisk t).mp ht)

def actualColour (t : Finset (Fin 8)) : Bool:=
  if ht : t∈P.contractedDisk then decide (P.x∈(P.originalOf t ht).val.val.val) else false

theorem actualColour_face (f : P.ContractedFace) :
    P.actualColour (P.contractedTri f).vertices=decide (P.x∈f.val.val.val) := by
  have ht : (P.contractedTri f).vertices∈P.contractedDisk:=
    (P.mem_contractedDisk _).mpr ⟨f,rfl⟩
  rw [actualColour,dite_eq_left ht]
  have he : P.originalOf (P.contractedTri f).vertices ht=f:=
    P.contractedTri_injective (P.originalOf_spec _ ht)
  rw [he]

def flags : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Flags:=fun i=>
  P.actualColour ((DiskCovering.N23.Lower.Residual.B14CentralCatalogue.faceList P.contractedDisk).getD i.val ∅)

theorem colour_eq (t : Finset (Fin 8)) (ht : t∈P.contractedDisk) :
    DiskCovering.N23.Lower.Residual.B14CentralCatalogue.colour P.contractedDisk P.flags t=P.actualColour t := by
  unfold DiskCovering.N23.Lower.Residual.B14CentralCatalogue.colour flags
  rw [DiskCovering.N23.Lower.Residual.B14CentralCatalogue.faceList_lookup P.contractedDisk P.contractedDisk_mem t ht]

theorem colour_face (f : P.ContractedFace) :
    DiskCovering.N23.Lower.Residual.B14CentralCatalogue.colour P.contractedDisk P.flags (P.contractedTri f).vertices=
      decide (P.x∈f.val.val.val) := by
  rw [P.colour_eq _ ((P.mem_contractedDisk _).mpr ⟨f,rfl⟩),P.actualColour_face]

theorem pure_colour (t : Finset (Fin 8)) (ht : t∈P.contractedDisk)
    (hroot : (7 : Fin 8)∉t) : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.colour P.contractedDisk P.flags t=false := by
  obtain ⟨f,rfl⟩:=(P.mem_contractedDisk t).mp ht
  rw [P.colour_face]
  apply decide_eq_false_iff_not.mpr
  intro hx
  exact hroot ((P.root_mem_contracted f).mpr (Or.inl hx))

def xSurvivors : Finset P.ContractedFace:=Finset.univ.filter (fun f=>P.x∈f.val.val.val)
def ySurvivors : Finset P.ContractedFace:=Finset.univ.filter (fun f=>P.y∈f.val.val.val)

theorem xSurvivors_original : P.xSurvivors.image P.originalLabel=D.starFaces P.x\D.starFaces P.y := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    have hx:=(Finset.mem_filter.mp hg).2
    have hnot:=P.retained_not_both g.val.val (Finset.mem_filter.mp g.property).2
    exact Finset.mem_sdiff.mpr ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hx,by
      intro hy;exact hnot ⟨hx,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hy⟩⟩
  · intro hf
    obtain ⟨hx,hy⟩:=Finset.mem_sdiff.mp hf
    have hc:=D.deep_star_central P.x_deep hx
    have hr : f∈P.retained:=Finset.mem_sdiff.mpr ⟨hc,by
      intro hh;exact hy (Finset.mem_inter.mp hh).2⟩
    let g : P.ContractedFace:=⟨⟨f,hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hx⟩,rfl⟩

theorem ySurvivors_original : P.ySurvivors.image P.originalLabel=D.starFaces P.y\D.starFaces P.x := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    have hy:=(Finset.mem_filter.mp hg).2
    have hnot:=P.retained_not_both g.val.val (Finset.mem_filter.mp g.property).2
    exact Finset.mem_sdiff.mpr ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hy,by
      intro hx;exact hnot ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hx,hy⟩⟩
  · intro hf
    obtain ⟨hy,hx⟩:=Finset.mem_sdiff.mp hf
    have hc:=D.deep_star_central P.y_deep hy
    have hr : f∈P.retained:=Finset.mem_sdiff.mpr ⟨hc,by
      intro hh;exact hx (Finset.mem_inter.mp hh).1⟩
    let g : P.ContractedFace:=⟨⟨f,hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hy⟩,rfl⟩

theorem xSurvivors_image : P.xSurvivors.image (fun f=>(P.contractedTri f).vertices)=
    DiskCovering.N23.Lower.Residual.B14CentralCatalogue.xFaces P.contractedDisk P.flags := by
  ext t
  constructor
  · intro ht
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    have hx:=(Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨(P.mem_contractedDisk _).mpr ⟨f,rfl⟩,
      (P.root_mem_contracted f).mpr (Or.inl hx),by rw [P.colour_face];simp [hx]⟩
  · intro ht
    obtain ⟨ht,hroot,hx⟩:=Finset.mem_filter.mp ht
    obtain ⟨f,rfl⟩:=(P.mem_contractedDisk t).mp ht
    rw [P.colour_face] at hx
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,of_decide_eq_true hx⟩,rfl⟩

theorem ySurvivors_image : P.ySurvivors.image (fun f=>(P.contractedTri f).vertices)=
    DiskCovering.N23.Lower.Residual.B14CentralCatalogue.yFaces P.contractedDisk P.flags := by
  ext t
  constructor
  · intro ht
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    have hy:=(Finset.mem_filter.mp hf).2
    have hn : P.x∉f.val.val.val:=by
      intro hx;exact P.retained_not_both f.val.val (Finset.mem_filter.mp f.property).2 ⟨hx,hy⟩
    exact Finset.mem_filter.mpr ⟨(P.mem_contractedDisk _).mpr ⟨f,rfl⟩,
      (P.root_mem_contracted f).mpr (Or.inr hy),by rw [P.colour_face];simp [hn]⟩
  · intro ht
    obtain ⟨ht,hroot,hx⟩:=Finset.mem_filter.mp ht
    obtain ⟨f,rfl⟩:=(P.mem_contractedDisk t).mp ht
    rw [P.colour_face] at hx
    have hn : P.x∉f.val.val.val:=of_decide_eq_false hx
    have hy:=((P.root_mem_contracted f).mp hroot).resolve_left hn
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩

theorem xFaces_card : (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.xFaces P.contractedDisk P.flags).card+2=D.degree P.x := by
  have hS:=congrArg Finset.card P.xSurvivors_original
  have hX:=congrArg Finset.card P.xSurvivors_image
  rw [Finset.card_image_of_injective _ P.originalLabel_injective] at hS
  rw [Finset.card_image_of_injective _ P.contractedTri_injective] at hX
  have hd:=Finset.card_sdiff_add_card_inter (D.starFaces P.x) (D.starFaces P.y)
  rw [P.shared_faces_two,D.starFaces_card (D.centralDeep_inner P.x_deep)] at hd
  omega

theorem yFaces_card : (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.yFaces P.contractedDisk P.flags).card+2=D.degree P.y := by
  have hS:=congrArg Finset.card P.ySurvivors_original
  have hY:=congrArg Finset.card P.ySurvivors_image
  rw [Finset.card_image_of_injective _ P.originalLabel_injective] at hS
  rw [Finset.card_image_of_injective _ P.contractedTri_injective] at hY
  have hd:=Finset.card_sdiff_add_card_inter (D.starFaces P.y) (D.starFaces P.x)
  rw [Finset.inter_comm (D.starFaces P.y),P.shared_faces_two,
    D.starFaces_card (D.centralDeep_inner P.y_deep)] at hd
  omega

private theorem rim_image : ∀ (i : Fin 7) (s : Finset (Fin 9)),
    i.castSucc∈s.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse ↔ DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i∈s := by native_decide

theorem shallow_mem_contracted (f : P.ContractedFace) (i : Fin 7) :
    i.castSucc∈(P.contractedTri f).vertices ↔ P.vertex (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i)∈f.val.val.val := by
  rw [P.contractedTri_vertices,rim_image]
  simp only [slot,faceLabels,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem exclusive_face {z w u : Fin D.m}
    (hz : z∈D.centralDeep) (hzw : VoronoiAdjacent D.center z w)
    (hzu : VoronoiAdjacent D.center z u) (hwu : VoronoiAdjacent D.center w u) :
    ∃ f : D.Face,z∈f.val ∧ u∈f.val ∧ w∉f.val := by
  obtain ⟨f₀,hf₀⟩:=D.three_cycle_is_face hzw hwu
    (voronoiDualGraph_symmetric D.center hzu)
  let T:=D.starFaces z∩D.starFaces u
  have hc : T.card=2 := by
    rw [D.starFaces_inter_card (D.centralDeep_inner hz) hzu.1,ite_eq_left hzu]
  have hex : ∃ f∈T,f≠f₀ := by
    by_contra hn
    push Not at hn
    have hsub : T⊆{f₀}:=by intro f hf;exact Finset.mem_singleton.mpr (hn f hf)
    have hle:=Finset.card_le_card hsub
    rw [hc,Finset.card_singleton] at hle
    omega
  obtain ⟨f,hf,hne⟩:=hex
  have hzmem:=((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp hf).1
  have humem:=((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp hf).2
  refine ⟨f,hzmem,humem,?_⟩
  intro hwmem
  apply hne
  apply Subtype.ext
  rw [hf₀]
  exact f.eq_three_members hzw.1 hzu.1 hwu.1 hzmem hwmem humem

def shallow (i : Fin 7) : Fin D.m:=P.vertex (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i)

theorem shallow_injective : Function.Injective P.shallow := by
  intro i j he
  have hh:=P.vertex_injective he
  exact Fin.ext (congrArg (fun j : Fin 9 => j.val) hh)

theorem changed_iff (i : Fin 7) :
    i∈DiskCovering.N23.Lower.Residual.B14CentralCatalogue.changed P.contractedDisk P.flags ↔
      P.shallow i∈D.commonNeighbors P.x P.y := by
  have hxu : P.x≠P.shallow i := by
    intro he
    exact P.deep_ne_rim P.x_deep i (he.trans (P.vertex_rim i))
  have hyu : P.y≠P.shallow i := by
    intro he
    exact P.deep_ne_rim P.y_deep i (he.trans (P.vertex_rim i))
  constructor
  · intro hi
    obtain ⟨⟨tx,htx,hix⟩,⟨ty,hty,hiy⟩⟩:=(Finset.mem_filter.mp hi).2
    rw [←P.xSurvivors_image] at htx
    rw [←P.ySurvivors_image] at hty
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp htx
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hty
    have hfx:=(Finset.mem_filter.mp hf).2
    have hgy:=(Finset.mem_filter.mp hg).2
    have hfu:=(P.shallow_mem_contracted f i).mp hix
    have hgu:=(P.shallow_mem_contracted g i).mp hiy
    exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
      ⟨hxu,D.witness f.val.val,D.witness_nearest _ hfx,D.witness_nearest _ hfu⟩,
      mem_neighbors.mpr
      ⟨hyu,D.witness g.val.val,D.witness_nearest _ hgy,D.witness_nearest _ hgu⟩⟩
  · intro hi
    obtain ⟨hx,hy⟩:=Finset.mem_inter.mp hi
    have hadjx:=mem_neighbors.mp hx
    have hadjy:=mem_neighbors.mp hy
    obtain ⟨fx,hfx,hfu,hfy⟩:=exclusive_face P.x_deep P.adjacent hadjx hadjy
    obtain ⟨fy,hgy,hgu,hgx⟩:=exclusive_face P.y_deep
      (voronoiDualGraph_symmetric D.center P.adjacent) hadjy hadjx
    have hfxC : fx∈D.centralFaces:=D.deep_star_central P.x_deep
      (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hfx)
    have hfyC : fy∈D.centralFaces:=D.deep_star_central P.y_deep
      (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr hgy)
    have hfxR : fx∈P.retained:=Finset.mem_sdiff.mpr ⟨hfxC,by
      intro h;exact hfy (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp h).2)⟩
    have hfyR : fy∈P.retained:=Finset.mem_sdiff.mpr ⟨hfyC,by
      intro h;exact hgx (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp h).1)⟩
    let f : P.ContractedFace:=⟨⟨fx,hfxC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfxR⟩⟩
    let g : P.ContractedFace:=⟨⟨fy,hfyC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfyR⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · refine ⟨(P.contractedTri f).vertices,?_,(P.shallow_mem_contracted f i).mpr hfu⟩
      rw [←P.xSurvivors_image]
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfx⟩,rfl⟩
    · refine ⟨(P.contractedTri g).vertices,?_,(P.shallow_mem_contracted g i).mpr hgu⟩
      rw [←P.ySurvivors_image]
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgy⟩,rfl⟩

theorem changed_image : (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.changed P.contractedDisk P.flags).image P.shallow=
    D.commonNeighbors P.x P.y := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact (P.changed_iff i).mp hi
  · intro hv
    have hs:=P.common_shallow hv
    have hm : v∈Finset.univ.image D.centralBoundary.vertex:=by
      rw [D.centralBoundary.vertex_image]
      exact hs
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hm
    let j : Fin 7:=Fin.cast P.rim i
    have he : P.shallow j=v := by
      exact (P.vertex_rim j).trans (by exact hi)
    exact Finset.mem_image.mpr ⟨j,(P.changed_iff j).mpr (he.symm ▸ hv),he⟩

theorem changed_card : (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.changed P.contractedDisk P.flags).card=2 := by
  have hc:=congrArg Finset.card P.changed_image
  rwa [Finset.card_image_of_injective _ P.shallow_injective,P.common_card] at hc

theorem flags_valid : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Valid P.contractedDisk P.flags := by
  refine ⟨P.pure_colour,?_,?_,P.changed_card⟩
  · have hc:=P.xFaces_card
    have hd:=D.interior_degree_four P.x (D.centralDeep_inner P.x_deep)
    change 4≤D.degree P.x at hd
    omega
  · have hc:=P.yFaces_card
    have hd:=D.interior_degree_four P.y (D.centralDeep_inner P.y_deep)
    change 4≤D.degree P.y at hd
    omega

def originalDisk : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram:=P.slots.image Subtype.val

theorem originalDisk_card : P.originalDisk.card=9 := by
  rw [originalDisk,Finset.card_image_of_injective _ Subtype.val_injective,
    slots,Finset.card_image_of_injective _ P.slot_injective,Finset.card_univ,
    Fintype.card_coe,P.central_faces_nine]

theorem slot_mem_originalDisk (f : P.OriginalFace) : (P.slot f).val∈P.originalDisk :=
  Finset.mem_image.mpr ⟨P.slot f,(P.mem_slots _).mpr ⟨f,rfl⟩,rfl⟩

theorem lift_actual_face (f : P.ContractedFace) :
    (P.contractedTri f).vertices.image
      (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.lift (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.colour P.contractedDisk P.flags
        (P.contractedTri f).vertices))=(P.slot f.val).val := by
  rw [P.colour_face,P.contractedTri_vertices]
  have hx : decide (P.x∈f.val.val.val)=decide ((7 : Fin 9)∈(P.slot f.val).val) := by
    simp only [slot,faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x]
  rw [hx]
  apply DiskCovering.N23.Lower.Residual.B14CentralCatalogue.lift_contract_surviving
  · exact P.faceLabels_card f.val.val f.val.property
  · change ¬((7 : Fin 9)∈P.faceLabels f.val.val ∧ 8∈P.faceLabels f.val.val)
    simpa only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]
      using P.retained_not_both f.val.val (Finset.mem_filter.mp f.property).2

theorem changed_face_original (i : Fin 7)
    (hi : i∈DiskCovering.N23.Lower.Residual.B14CentralCatalogue.changed P.contractedDisk P.flags) :
    ({7,8,DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i} : Finset (Fin 9))∈P.originalDisk := by
  have hh:=(P.changed_iff i).mp hi
  obtain ⟨hx,hy⟩:=Finset.mem_inter.mp hh
  obtain ⟨f,hf⟩:=D.three_cycle_is_face P.adjacent (mem_neighbors.mp hy)
    (voronoiDualGraph_symmetric D.center (mem_neighbors.mp hx))
  have hC : f∈D.centralFaces := by
    apply (D.mem_centralFaces f).mpr
    rw [hf]
    intro v hv
    rcases (show v=P.x ∨ v=P.y ∨ v=P.shallow i by simpa using hv) with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp P.x_deep).1
    · exact (Finset.mem_sdiff.mp P.y_deep).1
    · exact P.vertex_mem _
  let g : P.OriginalFace:=⟨f,hC⟩
  have he : (P.slot g).val=({7,8,DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i} : Finset (Fin 9)) := by
    apply Finset.image_injective P.vertex_injective
    rw [P.slot_image]
    simp only [Finset.image_insert,Finset.image_singleton,P.vertex_x,P.vertex_y]
    exact hf
  exact he ▸ P.slot_mem_originalDisk g

theorem split_subset_original : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.split P.contractedDisk P.flags⊆P.originalDisk := by
  intro t ht
  rcases Finset.mem_union.mp ht with ht | ht
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨f,rfl⟩:=(P.mem_contractedDisk u).mp hu
    rw [P.lift_actual_face]
    exact P.slot_mem_originalDisk f.val
  · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    exact P.changed_face_original i hi

/-- The actual original nine-face disk is exactly the finite inverse
split. This is an equality of the original labelled face sets. -/
theorem split_eq_original : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.split P.contractedDisk P.flags=P.originalDisk := by
  apply Finset.eq_of_subset_of_card_le P.split_subset_original
  rw [DiskCovering.N23.Lower.Residual.B14CentralCatalogue.split_card P.contractedDisk P.contractedDisk_mem P.flags P.flags_valid,
    P.originalDisk_card]

theorem original_mem_supplied : P.originalDisk∈DiskCovering.N23.Lower.Residual.B14CentralCatalogue.supplied := by
  rw [←P.split_eq_original]
  exact DiskCovering.N23.Lower.Residual.B14CentralCatalogue.split_mem P.contractedDisk P.contractedDisk_mem P.flags P.flags_valid

theorem original_representative :
    ∃ q₀∈DiskCovering.N23.Lower.Residual.B14CentralCatalogue.representatives,∃ s : Fin 7,∃ rev swap : Bool,
      DiskCovering.N23.Lower.Residual.B14CentralCatalogue.relabel s rev swap q₀=P.originalDisk :=
  DiskCovering.N23.Lower.Residual.B14CentralCatalogue.supplied_representative _ P.original_mem_supplied

end
end DiskCovering.N23.Lower.Residual.B14DoubleCore.Data
