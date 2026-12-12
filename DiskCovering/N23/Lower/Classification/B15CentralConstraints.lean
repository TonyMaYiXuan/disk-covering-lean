module

public import DiskCovering.N23.Lower.Classification.FanZeros
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

/-! The two local rejections in the supplied B15 pair directory are
consequences of the same actual diagram. Exterior neighbours are the
middle vertices of the constructed exterior star path; a zero fan and
the alleged opposite central chord would give a forbidden four-clique.
Neither conclusion is supplied as a catalogue assumption.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover)

def centralNeighbors (i : Fin D.centralBoundary.size) : Finset (Fin D.m) :=
  (neighbors D.center (D.centralBoundary.vertex i)).filter (fun v => v∈D.centralBlock)

theorem outer_neighbor_in_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) {v : Fin D.m}
    (hv : v∈neighbors D.center (D.centralBoundary.vertex i))
    (ho : v∈D.boundaryOwners) :
    ∃ k : Fin (D.fanLength i+1), v=D.boundary.owner (D.fanOwner hq i k) := by
  let P := D.externalStar i
  obtain ⟨f,hif,hvf⟩ := neighbor_has_face D.normalizedCover (D.centralVertex_inner i) hv
  have hf : ¬f.val⊆D.centralBlock := by
    intro hQ
    exact (D.no_outside_iff hq v).mp (hQ hvf) ho
  obtain ⟨j,hj⟩ := P.face_complete f hf hif
  have hv' : v∈(P.face j).val := hj.symm ▸ hvf
  rw [P.face_vertices] at hv'
  have hne : v≠D.centralBoundary.vertex i := (mem_neighbors.mp hv).1.symm
  have hk : ∃ k : Fin P.length, v=P.vertex k := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv'
    rcases hv' with hv' | hv' | hv'
    · exact (hne hv').elim
    · exact ⟨⟨j.val,by have h := j.isLt; omega⟩,hv'⟩
    · exact ⟨⟨j.val+1,by have h := j.isLt; omega⟩,hv'⟩
  obtain ⟨k,hk⟩ := hk
  have hk0 : 0<k.val := by
    by_contra hn
    have he : k=⟨0,by have h := P.length_ge_two; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [he,P.first_eq] at hk
    exact D.centralVertex_inner _ (hk ▸ ho)
  have hklast : k.val<P.length-1 := by
    by_contra hn
    have he : k=⟨P.length-1,by have h := P.length_ge_two; omega⟩ := by
      apply Fin.ext
      have h := k.isLt
      dsimp only
      omega
    rw [he,P.last_eq] at hk
    exact D.centralVertex_inner _ (hk ▸ ho)
  let l : Fin (D.fanLength i+1) :=
    ⟨k.val-1,by
      have h := D.externalStar_length i
      change P.length=D.fanLength i+3 at h
      omega⟩
  refine ⟨l,?_
    ⟩
  rw [D.fanOwner_label]
  have he : (⟨l.val+1,by
      have h := D.externalStar_length i
      change P.length=D.fanLength i+3 at h
      have hl := l.isLt
      omega⟩ : Fin P.length)=k := by
    apply Fin.ext
    dsimp only [l]
    omega
  rw [he]
  exact hk

theorem shallow_degree_le_central_add_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    (neighbors D.center (D.centralBoundary.vertex i)).card ≤
      (D.centralNeighbors i).card+D.fanLength i+1 := by
  let O := (Finset.univ : Finset (Fin (D.fanLength i+1))).image
    (fun k => D.boundary.owner (D.fanOwner hq i k))
  have hO : O.card=D.fanLength i+1 := by
    change ((Finset.univ : Finset (Fin (D.fanLength i+1))).image
      (D.boundary.owner ∘ D.fanOwner hq i)).card = _
    rw [Finset.card_image_of_injective _
      (D.owner_injective.comp (D.fanOwner_injective hq i)),Finset.card_univ,Fintype.card_fin]
  have hsub : neighbors D.center (D.centralBoundary.vertex i)⊆D.centralNeighbors i∪O := by
    intro v hv
    by_cases hQ : v∈D.centralBlock
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hQ⟩)
    · have ho : v∈D.boundaryOwners := by
        by_contra hn
        exact hQ ((D.no_outside_iff hq v).mpr hn)
      obtain ⟨k,hk⟩ := D.outer_neighbor_in_fan hq i hv ho
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk.symm⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hO] at h
  omega

theorem four_le_central_add_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : 4≤(D.centralNeighbors i).card+D.fanLength i+1 := by
  have hd := D.interior_degree_four (D.centralBoundary.vertex i)
    (D.centralBlock_interior (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).1)
  exact hd.trans (D.shallow_degree_le_central_add_fan hq i)

private theorem face_adjacent {a b : Fin D.m} (f : D.Face) (hne : a≠b)
    (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hne,f.witness,D.witness_nearest f ha,D.witness_nearest f hb⟩

theorem zero_fan_no_central_chord (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    ¬VoronoiAdjacent D.center
      (D.centralBoundary.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i))
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) := by
  intro hchord
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i
  let n := finRotate D.centralBoundary.size i
  let o := D.boundary.owner (D.supportOwner i)
  have hs := (D.fan_zero_iff_support_repeat hq i).mp hi
  have hp : finRotate D.centralBoundary.size p=i := by
    exact (finRotate D.centralBoundary.size).apply_symm_apply i
  have hprev : (D.centralBoundary.outsideFace p).val=
      {D.centralBoundary.vertex p,D.centralBoundary.vertex i,o} := by
    rw [D.support_face_vertices,hp,hs]
  have hnext : (D.centralBoundary.outsideFace i).val=
      {D.centralBoundary.vertex i,D.centralBoundary.vertex n,o} :=
    D.support_face_vertices i
  have hne (j : Fin D.centralBoundary.size) : D.centralBoundary.vertex j≠o := by
    intro he
    exact D.centralVertex_inner j (he.symm ▸ D.boundary.owner_boundary (D.supportOwner i))
  have hpi : VoronoiAdjacent D.center (D.centralBoundary.vertex i)
      (D.centralBoundary.vertex p) := by
    have h := D.centralRim_adjacent p
    rw [hp] at h
    exact voronoiDualGraph_symmetric D.center h
  have hin := D.centralRim_adjacent i
  have hio : VoronoiAdjacent D.center (D.centralBoundary.vertex i) o :=
    D.face_adjacent (D.centralBoundary.outsideFace i) (hne i)
      (by rw [hnext]; simp) (by rw [hnext]; simp)
  have hpo : VoronoiAdjacent D.center (D.centralBoundary.vertex p) o :=
    D.face_adjacent (D.centralBoundary.outsideFace p) (hne p)
      (by rw [hprev]; simp) (by rw [hprev]; simp)
  have hno : VoronoiAdjacent D.center (D.centralBoundary.vertex n) o :=
    D.face_adjacent (D.centralBoundary.outsideFace i) (hne n)
      (by rw [hnext]; simp) (by rw [hnext]; simp)
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    hpi hin hio hchord hpo hno

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
