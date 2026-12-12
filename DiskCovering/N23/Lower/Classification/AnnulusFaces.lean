module

public import DiskCovering.N23.Lower.Classification.FaceCensus
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

/-! The cap-free collar is extracted from the original faces.  Its B+s
faces are exhausted by the B outer edges and the s central rim edges.
No supplied triangulation or catalogue coverage is an assumption here. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def boundaryFace (i : Fin D.B) : D.Face :=
  Classical.choose (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face
    D.boundary D.normalizedCover D.rho_half i)

theorem boundaryFace_direction (i : Fin D.B) :
    (D.boundary.owner i, D.boundary.owner (D.boundary.next i)) ∈
      directedEdges (positiveTriangle (D.boundaryFace i)) :=
  Classical.choose_spec (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face
    D.boundary D.normalizedCover D.rho_half i)

theorem boundaryFace_contains (i : Fin D.B) :
    D.boundary.owner i ∈ (D.boundaryFace i).val ∧
    D.boundary.owner (D.boundary.next i) ∈ (D.boundaryFace i).val := by
  obtain ⟨_, _, ha, hb, _⟩ := directed_edge_owners
    D.normalizedCover (D.boundaryFace i) (D.boundaryFace_direction i)
  exact ⟨ha, hb⟩

theorem boundaryFace_unique (i : Fin D.B) (f : D.Face)
    (ha : D.boundary.owner i ∈ f.val)
    (hb : D.boundary.owner (D.boundary.next i) ∈ f.val) : f = D.boundaryFace i :=
  directed_edge_unique D.normalizedCover f (D.boundaryFace i) _
    (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary
      D.normalizedCover D.rho_half i f ha hb) (D.boundaryFace_direction i)

def boundaryThird (i : Fin D.B) : Fin D.m :=
  Classical.choose (face_exists_third_label (D.boundaryFace i)
    (D.boundary.owner i) (D.boundary.owner (D.boundary.next i)))

theorem boundaryThird_spec (i : Fin D.B) :
    D.boundaryThird i ∈ (D.boundaryFace i).val ∧
      D.boundaryThird i ≠ D.boundary.owner i ∧
      D.boundaryThird i ≠ D.boundary.owner (D.boundary.next i) :=
  Classical.choose_spec (face_exists_third_label (D.boundaryFace i)
    (D.boundary.owner i) (D.boundary.owner (D.boundary.next i)))

theorem boundaryFace_vertices (i : Fin D.B) :
    (D.boundaryFace i).val =
      {D.boundary.owner i, D.boundary.owner (D.boundary.next i), D.boundaryThird i} :=
  (D.boundaryFace i).eq_three_members
    (D.boundary.neighbor_labels_ne (by have h := D.thirteen_le_boundary; have hc : D.boundary.count = D.B := rfl; omega) i)
    (D.boundaryThird_spec i).2.1.symm (D.boundaryThird_spec i).2.2.symm
    (D.boundaryFace_contains i).1 (D.boundaryFace_contains i).2
    (D.boundaryThird_spec i).1

theorem boundaryThird_inner (hc : D.capCount = 0) (i : Fin D.B) :
    D.boundaryThird i ∉ D.boundaryOwners := by
  intro ht
  apply D.no_outer_face_of_zero_caps hc (D.boundaryFace i)
  rw [D.boundaryFace_vertices]
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact D.boundary.owner_boundary i
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact D.boundary.owner_boundary _
  · simpa only [Finset.mem_singleton.mp ha] using ht

theorem boundaryFace_outer_members (hc : D.capCount = 0) (i j : Fin D.B) :
    D.boundary.owner j ∈ (D.boundaryFace i).val ↔
      j = i ∨ j = D.boundary.next i := by
  rw [D.boundaryFace_vertices]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (ha | ha | ha)
    · exact Or.inl (D.owner_injective ha)
    · exact Or.inr (D.owner_injective ha)
    · exact (D.boundaryThird_inner hc i (ha ▸ D.boundary.owner_boundary j)).elim
  · rintro (rfl | rfl) <;> simp

theorem boundaryFace_injective (hc : D.capCount = 0) :
    Function.Injective D.boundaryFace := by
  intro i j hij
  have hi : i = j ∨ i = D.boundary.next j := by
    apply (D.boundaryFace_outer_members hc j i).mp
    rw [← hij]
    exact (D.boundaryFace_contains i).1
  have hn : D.boundary.next i = j ∨ D.boundary.next i = D.boundary.next j := by
    apply (D.boundaryFace_outer_members hc j (D.boundary.next i)).mp
    rw [← hij]
    exact (D.boundaryFace_contains i).2
  rcases hi with he | he
  · exact he
  rcases hn with hn | hn
  · have hf := D.boundaryFace_direction i
    have hp : (D.boundary.owner i, D.boundary.owner (D.boundary.next i)) =
        (D.boundary.owner (D.boundary.next j), D.boundary.owner j) :=
      Prod.ext (congrArg D.boundary.owner he) (congrArg D.boundary.owner hn)
    rw [hij, hp] at hf
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover
      (D.boundaryFace j) (D.boundaryFace_direction j) hf).elim
  · exact D.boundary.next_injective hn

theorem boundaryFace_exterior (i : Fin D.B) : D.boundaryFace i ∈ D.exteriorFaces := by
  apply (D.mem_exteriorFaces _).mpr
  intro hf
  exact mem_interiorSites.mp
    (D.centralBlock_interior (hf (D.boundaryFace_contains i).1))
    (D.boundary.owner_boundary i)

theorem centralVertex_inner (i : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex i ∉ D.boundaryOwners := by
  have hm : D.centralBoundary.vertex i ∈ D.centralBlock ∩ shellSites D.center :=
    D.centralBoundary.vertex_mem i
  exact mem_interiorSites.mp (D.centralBlock_interior (Finset.mem_inter.mp hm).1)

theorem rimFace_inner_members (i j : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex j ∈ (D.centralBoundary.outsideFace i).val ↔
      j = i ∨ j = finRotate D.centralBoundary.size i := by
  rw [D.centralBoundary.outside_vertices]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (ha | ha | ha)
    · exact Or.inl (D.centralBoundary.vertex.injective ha)
    · exact Or.inr (D.centralBoundary.vertex.injective ha)
    · exact (D.centralVertex_inner j
        (ha.symm ▸ D.centralBoundary.support_outer i)).elim
  · rintro (rfl | rfl) <;> simp

theorem rimFace_outer_member (i : Fin D.centralBoundary.size) {a : Fin D.m}
    (ha : a ∈ D.boundaryOwners) (hf : a ∈ (D.centralBoundary.outsideFace i).val) :
    a = D.centralBoundary.support i := by
  rw [D.centralBoundary.outside_vertices] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with he | he | he
  · exact (D.centralVertex_inner i (he ▸ ha)).elim
  · exact (D.centralVertex_inner _ (he ▸ ha)).elim
  · exact he

theorem rimFace_injective : Function.Injective D.centralBoundary.outsideFace := by
  intro i j hij
  have hi : i = j ∨ i = finRotate D.centralBoundary.size j := by
    apply (D.rimFace_inner_members j i).mp
    rw [← hij, D.centralBoundary.outside_vertices]
    simp
  have hn : finRotate D.centralBoundary.size i = j ∨
      finRotate D.centralBoundary.size i = finRotate D.centralBoundary.size j := by
    apply (D.rimFace_inner_members j (finRotate D.centralBoundary.size i)).mp
    rw [← hij, D.centralBoundary.outside_vertices]
    simp
  rcases hi with he | he
  · exact he
  rcases hn with hn | hn
  · have hf := D.centralBoundary.outside_edge i
    have hp : (D.centralBoundary.vertex (finRotate D.centralBoundary.size i),
        D.centralBoundary.vertex i) =
        (D.centralBoundary.vertex j,
          D.centralBoundary.vertex (finRotate D.centralBoundary.size j)) :=
      Prod.ext (congrArg D.centralBoundary.vertex hn)
        (congrArg D.centralBoundary.vertex he)
    rw [hij, hp] at hf
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover
      (D.centralBoundary.outsideFace j) (D.centralBoundary.outside_edge j) hf).elim
  · exact (finRotate D.centralBoundary.size).injective hn

theorem boundaryFace_ne_rimFace (i : Fin D.B) (j : Fin D.centralBoundary.size) :
    D.boundaryFace i ≠ D.centralBoundary.outsideFace j := by
  intro h
  have ha := (D.boundaryFace_contains i).1
  have hb := (D.boundaryFace_contains i).2
  rw [h] at ha hb
  have he := (D.rimFace_outer_member j (D.boundary.owner_boundary i) ha).trans
    (D.rimFace_outer_member j (D.boundary.owner_boundary _) hb).symm
  exact D.boundary.neighbor_labels_ne
    (by have h := D.thirteen_le_boundary; have hc : D.boundary.count = D.B := rfl; omega) i he

def collarFace : Fin D.B ⊕ Fin D.centralBoundary.size → D.Face
  | .inl i => D.boundaryFace i
  | .inr i => D.centralBoundary.outsideFace i

theorem collarFace_injective (hc : D.capCount = 0) : Function.Injective D.collarFace := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (D.boundaryFace_injective hc hij)
      | inr j => exact (D.boundaryFace_ne_rimFace i j hij).elim
  | inr i =>
      cases j with
      | inl j => exact (D.boundaryFace_ne_rimFace j i hij.symm).elim
      | inr j => exact congrArg Sum.inr (D.rimFace_injective hij)

theorem collarFace_exterior (i : Fin D.B ⊕ Fin D.centralBoundary.size) :
    D.collarFace i ∈ D.exteriorFaces := by
  cases i with
  | inl i => exact D.boundaryFace_exterior i
  | inr i =>
      exact (D.mem_exteriorFaces _).mpr
        (D.centralBoundary.outside_not_subset D.centralBlock_interior i)

/-- Counting the two actual boundary families proves completeness; this
is the geometric-to-combinatorial bridge for cap-free source rows. -/
theorem collarFace_image (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Finset.univ.image D.collarFace = D.exteriorFaces := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact D.collarFace_exterior i
  · rw [Finset.card_image_of_injective _ (D.collarFace_injective hc),
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      D.exterior_face_count, hq, D.centralBoundary_size]
    omega

theorem collarFace_complete (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (f : D.Face) (hf : f ∈ D.exteriorFaces) :
    (∃ i, f = D.boundaryFace i) ∨ (∃ i, f = D.centralBoundary.outsideFace i) := by
  rw [← D.collarFace_image hq hc] at hf
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp hf
  cases i with
  | inl i => exact Or.inl ⟨i, he.symm⟩
  | inr i => exact Or.inr ⟨i, he.symm⟩

theorem boundaryThird_centralShell (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (i : Fin D.B) : D.boundaryThird i ∈ D.centralShell := by
  have hi := D.boundaryThird_inner hc i
  have hQ := (D.no_outside_iff hq (D.boundaryThird i)).mpr hi
  have hs : D.boundaryThird i ∈ shellSites D.center := by
    by_contra hn
    exact D.exterior_vertex_not_deep (D.boundaryFace i)
      ((D.mem_exteriorFaces _).mp (D.boundaryFace_exterior i))
      (D.boundaryThird_spec i).1 (Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hi, hn⟩)
  exact Finset.mem_inter.mpr ⟨hQ, hs⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
