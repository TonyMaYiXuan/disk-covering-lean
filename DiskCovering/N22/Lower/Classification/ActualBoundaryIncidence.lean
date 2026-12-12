module

public import DiskCovering.N22.Lower.Classification.BoundaryOrientation
public import DiskCovering.N22.Lower.Classification.BoundaryChordOrder
public import DiskCovering.N22.Lower.Classification.FillingInterior

@[expose] public section

/-! Exact one/two face incidence in the complete actual center complex.
The boundary edges are precisely the original consecutive owner pairs. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped Classical BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def ownerBoundaryEdges : Finset (Sym2 (Fin D.m)) :=
  Finset.univ.image (fun i : Fin D.B =>
    s(D.boundary.owner i,D.boundary.owner (D.boundary.next i)))

theorem boundary_owner_of_cell {p : Point} {i : Fin D.m}
    (hp : sqNorm p=1) (hi : VoronoiCell D.center i p) : i∈D.boundaryOwners := by
  change i∈unitBoundaryCells D.center
  simp only [unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨p,hp,hi⟩

theorem pair_mem_ownerBoundaryEdges_iff (i j : Fin D.m) (hij : i≠j) :
    s(i,j)∈D.ownerBoundaryEdges ↔
      ∃ p : Point,sqNorm p=1 ∧ VoronoiCell D.center i p ∧ VoronoiCell D.center j p := by
  constructor
  · intro he
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp he
    have hcells := D.boundary.switch_cells a
    rcases Sym2.eq_iff.mp ha with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨D.boundary.switch a,D.boundary.switch_unit a,h0 ▸ hcells.1,h1 ▸ hcells.2⟩
    · exact ⟨D.boundary.switch a,D.boundary.switch_unit a,h1 ▸ hcells.2,h0 ▸ hcells.1⟩
  · rintro ⟨p,hp,hi,hj⟩
    obtain ⟨a,ha⟩ := (D.owner_iff i).mp (D.boundary_owner_of_cell hp hi)
    obtain ⟨b,hb⟩ := (D.owner_iff j).mp (D.boundary_owner_of_cell hp hj)
    have hab : a≠b := by intro h; exact hij (ha.symm.trans (h ▸ hb))
    have hnext := D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
      a b hab hp (by simpa only [ha] using hi) (by simpa only [hb] using hj)
    rcases hnext with hnext | hnext
    · apply Finset.mem_image.mpr
      exact ⟨a,Finset.mem_univ _,by simp only [hnext,ha,hb]⟩
    · apply Finset.mem_image.mpr
      refine ⟨b,Finset.mem_univ _,?_⟩
      rw [hnext,ha,hb]
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)

theorem actual_edge_has_face {i j : Fin D.m}
    (h : voronoiDualGraph D.center i j) : ∃ f : D.Face,i∈f.val ∧ j∈f.val := by
  by_cases hboundary : ∃ p : Point,sqNorm p=1 ∧
      VoronoiCell D.center i p ∧ VoronoiCell D.center j p
  · obtain ⟨p,hp,hi,hj⟩ := hboundary
    obtain ⟨q,k,_,hki,hkj,hqi,hqj,hqk⟩ := boundary_switch_has_inner_triple
      D.normalizedCover D.rho_half h.1 hp hi hj
    obtain ⟨f,hf,_⟩ := D.triple_tie_exhaustive h.1 hkj.symm hki.symm hqi hqj hqk
    exact ⟨f,by rw [hf]; simp,by rw [hf]; simp⟩
  · obtain ⟨p,q,hpi,hpj,hp,hqi,hqj,hq⟩ :=
      shared_pair_cell_extrema_are_boundary_or_face D.center D.distinct
        D.prepared.general_position.no_three h.1 h.2
    rcases hp with hp | ⟨f,hif,hjf,_⟩
    · exact (hboundary ⟨p,hp,hpi,hpj⟩).elim
    · exact ⟨f,hif,hjf⟩

theorem boundary_pair_faces_card {i j : Fin D.m} (hij : i≠j)
    {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell D.center i p) (hj : VoronoiCell D.center j p) :
    (D.pairFaces i j).card=1 := by
  obtain ⟨f,hfi,hfj⟩ := D.actual_edge_has_face ⟨hij,p,hi,hj⟩
  have heq : D.pairFaces i j={f} := by
    ext g
    simp only [D.mem_pairFaces,Finset.mem_singleton]
    constructor
    · rintro ⟨hgi,hgj⟩
      exact DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover
        hij hp hi hj g f hgi hgj hfi hfj
    · intro hg
      subst g
      exact ⟨hfi,hfj⟩
  simp [heq]

theorem nonboundary_pair_faces_card {i j : Fin D.m}
    (h : voronoiDualGraph D.center i j)
    (hn : ¬∃ p : Point,sqNorm p=1 ∧ VoronoiCell D.center i p ∧ VoronoiCell D.center j p) :
    (D.pairFaces i j).card=2 := by
  obtain ⟨f,hfi,hfj⟩ := D.actual_edge_has_face h
  have hsecond := DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second
    D.normalizedCover f hfi hfj h.1
  rcases hsecond with hb | ⟨g,hgf,hgi,hgj⟩
  · exact (hn hb).elim
  · have hsub : ({f,g}:Finset D.Face)⊆D.pairFaces i j := by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hz
      · rw [he]
        exact (D.mem_pairFaces f i j).mpr ⟨hfi,hfj⟩
      · have he := Finset.mem_singleton.mp hz
        subst z
        exact (D.mem_pairFaces g i j).mpr ⟨hgi,hgj⟩
    have hlo := Finset.card_le_card hsub
    have hhi := D.pairFaces_card_le_two i j h.1
    have hcard : ({f,g}:Finset D.Face).card=2 := by simp [hgf.symm]
    rw [hcard] at hlo
    omega

theorem actual_pair_incidence (i j : Fin D.m)
    (h : voronoiDualGraph D.center i j) :
    (Finset.univ.filter (fun f : D.Face => s(i,j)∈f.linkTriangle.edges)).card=
      if s(i,j)∈D.ownerBoundaryEdges then 1 else 2 := by
  have heq : Finset.univ.filter (fun f : D.Face => s(i,j)∈f.linkTriangle.edges)=
      D.pairFaces i j := by
    ext f
    simp [pairFaces,DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle_edge,h.1]
  rw [heq]
  by_cases hb : s(i,j)∈D.ownerBoundaryEdges
  · obtain ⟨p,hp,hi,hj⟩ := (D.pair_mem_ownerBoundaryEdges_iff i j h.1).mp hb
    simpa only [ite_eq_left hb] using D.boundary_pair_faces_card h.1 hp hi hj
  · have hn : ¬∃ p : Point,sqNorm p=1 ∧ VoronoiCell D.center i p ∧ VoronoiCell D.center j p := by
      intro hp
      exact hb ((D.pair_mem_ownerBoundaryEdges_iff i j h.1).mpr hp)
    simpa only [ite_eq_right hb] using D.nonboundary_pair_faces_card h hn

theorem ownerBoundaryEdges_at_owner (i : Fin D.B) (e : Sym2 (Fin D.m)) :
    (e∈D.ownerBoundaryEdges ∧ D.boundary.owner i∈e) ↔
      e=s(D.boundary.owner i,D.boundary.owner (D.boundary.next i)) ∨
      e=s(D.boundary.owner ((finRotate D.B).symm i),D.boundary.owner i) := by
  let prev := (finRotate D.B).symm i
  have hp : D.boundary.next prev=i := by
    rw [D.boundary_next_eq_rotate]
    exact (finRotate D.B).apply_symm_apply i
  constructor
  · rintro ⟨he,hmem⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    subst e
    rcases Sym2.mem_iff.mp hmem with h | h
    · have hji : j=i := D.owner_injective h.symm
      subst j
      exact Or.inl rfl
    · have hni : D.boundary.next j=i := D.owner_injective h.symm
      have hjp : j=prev := by
        rw [D.boundary_next_eq_rotate] at hni
        exact (finRotate D.B).injective (hni.trans ((finRotate D.B).apply_symm_apply i).symm)
      subst j
      exact Or.inr (by rw [hp])
  · rintro (h | h)
    · subst e
      exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,by simp⟩
    · subst e
      refine ⟨Finset.mem_image.mpr ⟨prev,Finset.mem_univ _,?_⟩,by simp⟩
      rw [hp]

def boundaryFace (i : Fin D.B) : D.Face := Classical.choose (D.exists_boundary_face_forward i)

theorem boundaryFace_forward (i : Fin D.B) :
    (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈(D.boundaryFace i).positiveEdges :=
  Classical.choose_spec (D.exists_boundary_face_forward i)

theorem boundaryFace_members (i : Fin D.B) :
    D.boundary.owner i∈(D.boundaryFace i).val ∧
      D.boundary.owner (D.boundary.next i)∈(D.boundaryFace i).val := by
  have h := (D.boundaryFace i).positive_edge_side D.prepared.general_position.no_three
    _ (D.boundaryFace_forward i)
  obtain ⟨_,k,_,_,ha,hb,_,_⟩ := h
  exact ⟨ha,hb⟩

theorem boundaryFace_edge (i : Fin D.B) :
    s(D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈
      (D.boundaryFace i).linkTriangle.edges := by
  apply ((D.boundaryFace i).linkTriangle_edge _ _).mpr
  exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by have := D.thirteen_le_boundary; omega) i,
    D.boundaryFace_members i⟩

theorem boundaryFace_unique (i : Fin D.B) (f : D.Face)
    (hf : s(D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈f.linkTriangle.edges) :
    f=D.boundaryFace i := by
  have hp := (f.linkTriangle_edge _ _).mp hf
  exact DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover hp.1
    (D.boundary.switch_unit i) (D.boundary.switch_cells i).1 (D.boundary.switch_cells i).2
    f (D.boundaryFace i) hp.2.1 hp.2.2
      (D.boundaryFace_members i).1 (D.boundaryFace_members i).2

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
