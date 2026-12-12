module

public import DiskCovering.N23.Lower.Classification.OuterCaps
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

/-! A consecutive outer ear is the whole original star of its tip.
The proof uses the ordered actual boundary link: the ear joins its two
endpoints, forcing that path to have one face. No deleted cover, new
triangulation, or geometric realization is assumed. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem path_end_face_length {v first last : Fin D.m}
    (P : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data D.center (fun _ => True) v first last)
    (f : D.Face) (hf : f.val={v,first,last}) : P.length=2 := by
  have hv : v∈f.val := by rw [hf];simp
  obtain ⟨i,hi⟩ := P.face_complete f trivial hv
  let a : Fin P.length := ⟨i.val,by have h:=i.isLt;omega⟩
  let b : Fin P.length := ⟨i.val+1,by have h:=i.isLt;omega⟩
  have ha : P.vertex a=first ∨ P.vertex a=last := by
    have hm : P.vertex a∈f.val := by rw [← hi,P.face_vertices];simp [a]
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (P.vertex_ne a)
  have hb : P.vertex b=first ∨ P.vertex b=last := by
    have hm : P.vertex b∈f.val := by rw [← hi,P.face_vertices];simp [b]
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (P.vertex_ne b)
  have ha0 : i.val=0 := by
    rcases ha with ha | ha
    · have h := congrArg Fin.val (P.vertex.injective (ha.trans P.first_eq.symm))
      exact h
    · have h := congrArg Fin.val (P.vertex.injective (ha.trans P.last_eq.symm))
      change i.val=P.length-1 at h
      have hi:=i.isLt
      omega
  have hbLast : i.val+1=P.length-1 := by
    rcases hb with hb | hb
    · have h := congrArg Fin.val (P.vertex.injective (hb.trans P.first_eq.symm))
      change i.val+1=0 at h
      omega
    · exact congrArg Fin.val (P.vertex.injective (hb.trans P.last_eq.symm))
  have hlen:=P.length_ge_two
  omega

theorem outer_ear_only_face (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,
      D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))})
    (g : D.Face) (hg : D.boundary.owner (finRotate D.B i)∈g.val) : g=f := by
  let j := finRotate D.B i
  let P := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer D.boundary D.normalizedCover D.rho_half j
  have hn : D.boundary.next j=finRotate D.B (finRotate D.B i) :=
    D.boundary.next_eq_finRotate j
  have hp : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j=i :=
    (finRotate D.B).symm_apply_apply i
  have hface : f.val={D.boundary.owner j,D.boundary.owner (D.boundary.next j),
      D.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j)} := by
    rw [hf,hn,hp]
    ext a
    simp only [j,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hlen : P.length=2 := D.path_end_face_length P f hface
  have hv : D.boundary.owner j∈f.val := by rw [hface];simp
  obtain ⟨a,ha⟩ := P.face_complete f trivial hv
  obtain ⟨b,hb⟩ := P.face_complete g trivial hg
  have hab : a=b := by
    apply Fin.ext
    have ha':=a.isLt
    have hb':=b.isLt
    omega
  exact hb.symm.trans ((congrArg P.face hab.symm).trans ha)

theorem outer_ear_tip_neighbors (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,
      D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))})
    {a : Fin D.m}
    (ha : VoronoiAdjacent D.center (D.boundary.owner (finRotate D.B i)) a) :
    a=D.boundary.owner i ∨ a=D.boundary.owner (finRotate D.B (finRotate D.B i)) := by
  obtain ⟨g,hg,ha'⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent ha)
  have htouch := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff g
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent ha)).mpr ⟨hg,ha'⟩
  have hsub : ({D.boundary.owner (finRotate D.B i),a} : Finset (Fin D.m))⊆g.val := htouch
  have he := D.outer_ear_only_face i f hf g (hsub (by simp))
  have hmem : a∈f.val := he ▸ hsub (by simp)
  rw [hf] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with hmem | hmem | hmem
  · exact Or.inl hmem
  · exact (ha.1 hmem.symm).elim
  · exact Or.inr hmem

theorem outer_ear_tip_no_inner_neighbor (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,
      D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))})
    {a : Fin D.m} (ha : a∈D.interiorSites) :
    ¬ VoronoiAdjacent D.center (D.boundary.owner (finRotate D.B i)) a := by
  intro hadj
  rcases D.outer_ear_tip_neighbors i f hf hadj with he | he
  · exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha (he.symm ▸ D.boundary.owner_boundary i)
  · exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha (he.symm ▸ D.boundary.owner_boundary _)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
