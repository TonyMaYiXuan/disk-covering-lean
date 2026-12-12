module

public import DiskCovering.N26.Lower.Residual.StarGroupSix
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N26.Lower.Residual.StarGroupSix
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.SevenEar
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler
open Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)

def central := faceSets D.center (originalBlock A.root)

theorem only_outer_face (total : (central A).card=8) (seven : (neighbors D.center A.root.val).card=7) :
    ∃ f : Finset (Fin D.m), (central A).filter (fun t => A.root.val∉t)={f} := by
  let z := A.root.val
  let T := Finset.univ.image (fun f : IncidentFace D.center z => f.val.val)
  have trace : T=(central A).filter (fun t => z∈t) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨t.val.prop,
        Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover A.root (origin_mem A.root) A.rootDeep t.val t.prop⟩,t.prop⟩
    · rintro hf
      obtain ⟨real,atZ⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_image.mpr ⟨⟨⟨f,(Finset.mem_filter.mp real).1⟩,atZ⟩,Finset.mem_univ _,rfl⟩
  have inject : Function.Injective (fun f : IncidentFace D.center z => f.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  have tc : T.card=7 := by
    rw [Finset.card_image_of_injective _ inject,Finset.card_univ,
      incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp A.root.property),seven]
  have sub : T⊆central A := by rw [trace]; exact Finset.filter_subset _ _
  have diff : (central A).filter (fun t => z∉t) = central A \ T := by
    ext s
    rw [trace]
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [diff]
  exact Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset sub,total,tc])

private theorem ends (i : Fin A.rim.size) :
    A.rim.vertex i∈(A.rim.insideFace i).val ∧
    A.rim.vertex (finRotate _ i)∈(A.rim.insideFace i).val := by
  obtain ⟨_,_,left,right,_,_,_,_⟩ := directed_edge_owners D.normalizedCover _ (A.rim.inside_edge i)
  exact ⟨left,right⟩

private theorem rim_sizes {k : ℕ} (h : k=8) (i : Fin k) :
    (finRotate k).symm i≠i ∧ i≠finRotate k i ∧ (finRotate k).symm i≠finRotate k i := by
  subst k
  have all : ∀ j : Fin 8,(finRotate 8).symm j≠j ∧ j≠finRotate 8 j ∧
    (finRotate 8).symm j≠finRotate 8 j := by native_decide
  exact all i

private theorem rim_root (i : Fin A.rim.size) : A.root.val≠A.rim.vertex i :=
  fun eq => A.rootDeep (eq.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem i)).2)

abbrev before (i : Fin A.rim.size) := A.rim.vertex ((finRotate _).symm i)
abbrev after (i : Fin A.rim.size) := A.rim.vertex (finRotate _ i)

structure Ear (i : Fin A.rim.size) : Prop where
  missing : ¬VoronoiAdjacent D.center A.root.val (A.rim.vertex i)
  adjacent : ∀ j,j≠i → VoronoiAdjacent D.center A.root.val (A.rim.vertex j)
  unique : (central A).filter (fun t => A.root.val∉t)={{before A i,A.rim.vertex i,after A i}}
  left : (A.rim.insideFace ((finRotate _).symm i)).val={before A i,A.rim.vertex i,after A i}
  right : (A.rim.insideFace i).val={before A i,A.rim.vertex i,after A i}
  chord : VoronoiAdjacent D.center (before A i) (after A i)
  spoke : ({A.root.val,before A i,after A i}:Finset (Fin D.m))∈central A
  others : ∀ j,j≠i → finRotate A.rim.size j≠i →
    ({A.root.val,A.rim.vertex j,A.rim.vertex (finRotate _ j)}:Finset (Fin D.m))∈central A

theorem complete (size : A.rim.size=8) (total : (central A).card=8)
    (full : originalBlock A.root=interiorSites D.center)
    (contained : neighbors D.center A.root.val⊆shellSites D.center)
    (seven : (neighbors D.center A.root.val).card=7) : ∃ i,Ear A i := by
  let z := A.root.val
  let v := A.rim.vertex
  let r := finRotate A.rim.size
  have image : Finset.univ.image v=shellSites D.center := by
    rw [A.rim.vertex_image,full]
    exact Finset.inter_eq_right.mpr (show shellSites D.center⊆interiorSites D.center from Finset.filter_subset _ _)
  let near := Finset.univ.filter (fun j => v j∈neighbors D.center z)
  have eq : near.image v=neighbors D.center z := by
    ext w
    constructor
    · rintro hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hj).2
    · intro hw
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (image.symm ▸ contained hw)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩
  have degree : near.card=7 := by
    rw [←eq,Finset.card_image_of_injective _ v.injective] at seven; exact seven
  have rem : (Finset.univ \ near).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,degree]
    omega
  obtain ⟨i,out⟩ := Finset.card_eq_one.mp rem
  have split (j : Fin A.rim.size) : j∉near ↔ j=i := by
    have := Finset.ext_iff.mp out j
    simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton] using this
  have missing : ¬VoronoiAdjacent D.center z (v i) := by
    have h := (split i).mpr rfl
    simpa [near,mem_neighbors] using h
  have adjacent (j : Fin A.rim.size) (dif : j≠i) : VoronoiAdjacent D.center z (v j) := by
    have h : j∈near := Classical.byContradiction (fun no => dif ((split j).mp no))
    exact mem_neighbors.mp (Finset.mem_filter.mp h).2
  obtain ⟨f,only⟩ := only_outer_face A total seven
  have inner (j : Fin A.rim.size) (atI : v i∈(A.rim.insideFace j).val) : (A.rim.insideFace j).val=f := by
    have no : z∉(A.rim.insideFace j).val := fun atZ => missing
      (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover _ (rim_root A i) atZ atI)
    have h : (A.rim.insideFace j).val∈(central A).filter (fun t => z∉t) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(A.rim.insideFace j).prop,A.rim.inside_subset j⟩,no⟩
    rwa [only,Finset.mem_singleton] at h
  have right := inner i (ends A i).1
  have back : finRotate A.rim.size (r.symm i)=i := r.apply_symm_apply i
  have left := inner (r.symm i) (by
    have hit := (ends A (r.symm i)).2
    rw [back] at hit
    exact hit)
  obtain ⟨prev,post,apart⟩ := rim_sizes size i
  have first : v (r.symm i)∈(A.rim.insideFace i).val := right.symm ▸ left ▸ (ends A (r.symm i)).1
  have shape := face_vertices_of_three D.normalizedCover (A.rim.insideFace i)
    (v.injective.ne prev) (v.injective.ne apart) (v.injective.ne post) first (ends A i).1 (ends A i).2
  have chord := Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover _ (v.injective.ne apart) first (ends A i).2
  have tri {a b : Fin A.rim.size} (ha : a≠i) (hb : b≠i) (ab : VoronoiAdjacent D.center (v a) (v b)) :
      ({z,v a,v b}:Finset (Fin D.m))∈central A := by
    have bz := adjacent b hb
    have vertex := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces D.normalizedCover
      D.prepared.private_points (adjacent a ha) ab ⟨bz.1.symm,bz.2.choose,bz.2.choose_spec.2,bz.2.choose_spec.1⟩
    exact Finset.mem_filter.mpr ⟨vertex,by
      intro w hw; simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact origin_mem A.root
      · exact (Finset.mem_inter.mp (A.rim.vertex_mem a)).1
      · exact (Finset.mem_inter.mp (A.rim.vertex_mem b)).1⟩
  refine ⟨i,missing,adjacent,?_,left.trans (right.symm.trans shape),shape,chord,tri prev post.symm chord,?_⟩
  · exact only.trans (congrArg (fun xs : Finset (Fin D.m) => ({xs}:Finset _)) (right.symm.trans shape))
  · intro j ja jb
    exact tri ja jb (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover _ (v.injective.ne (rim_sizes size j).2.1)
      (ends A j).1 (ends A j).2)

end
end DiskCovering.N26.Lower.Residual.Star.SevenEar
