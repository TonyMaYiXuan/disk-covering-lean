module

public import DiskCovering.N23.Lower.Classification.CentralCycle
public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

/-! Counts refer to the complete original Voronoi face family. In
particular `capCount` counts genuine OOO faces, and a source subnetwork
cannot silently redefine it. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def centralFaces : Finset D.Face := Finset.univ.filter (fun f => f.val ⊆ D.centralBlock)
def exteriorFaces : Finset D.Face := Finset.univ \ D.centralFaces
def outerFaces : Finset D.Face := Finset.univ.filter (fun f => f.val ⊆ D.boundaryOwners)
def capCount : ℕ := D.outerFaces.card

theorem mem_centralFaces (f : D.Face) : f ∈ D.centralFaces ↔ f.val ⊆ D.centralBlock := by
  simp only [centralFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_exteriorFaces (f : D.Face) : f ∈ D.exteriorFaces ↔ ¬ f.val ⊆ D.centralBlock := by
  simp only [exteriorFaces, Finset.mem_sdiff, Finset.mem_univ, D.mem_centralFaces, true_and]

theorem mem_outerFaces (f : D.Face) : f ∈ D.outerFaces ↔ f.val ⊆ D.boundaryOwners := by
  simp only [outerFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem centralFaces_image : D.centralFaces.image Subtype.val =
    DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center D.centralBlock := by
  ext s
  constructor
  · intro hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨f.property, (D.mem_centralFaces f).mp hf⟩
  · intro hs
    obtain ⟨hf, hQ⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_image.mpr ⟨⟨s, hf⟩, (D.mem_centralFaces _).mpr hQ, rfl⟩

theorem centralFaces_card : D.centralFaces.card =
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center D.centralBlock).card := by
  rw [← D.centralFaces_image, Finset.card_image_of_injective _ Subtype.val_injective]

theorem full_face_count : Fintype.card D.Face + D.B + 2 = 2 * D.m := by
  rw [Fintype.card_coe]
  exact DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half

theorem central_face_count' : D.centralFaces.card + D.centralShell.card + 2 =
    2 * D.centralBlock.card := by
  rw [D.centralFaces_card]
  exact D.central_face_count

theorem faces_partition_count : D.centralFaces.card + D.exteriorFaces.card =
    Fintype.card D.Face := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D.centralFaces)
  simpa only [exteriorFaces, Finset.card_univ, Nat.add_comm] using h

/-- Every noncentral interior site is retained in this count, even before
the later exclusions force the outside count to vanish. -/
theorem exterior_face_count : D.exteriorFaces.card =
    D.B + D.centralShell.card + 2 * D.outsideCentral.card := by
  have hall := D.full_face_count
  have hinside := D.central_face_count'
  have hp := D.faces_partition_count
  have hm := D.boundary_add_interior
  have hI := D.interior_split
  have hQ := D.centralBlock_card
  omega

theorem outerFaces_exterior : D.outerFaces ⊆ D.exteriorFaces := by
  intro f hf
  apply (D.mem_exteriorFaces f).mpr
  intro hQ
  have hi := f.labels_mem 0
  exact mem_interiorSites.mp (D.centralBlock_interior (hQ hi))
    ((D.mem_outerFaces f).mp hf hi)

theorem capCount_le_exterior : D.capCount ≤ D.exteriorFaces.card :=
  Finset.card_le_card D.outerFaces_exterior

theorem no_outer_face_of_zero_caps (hc : D.capCount = 0) (f : D.Face) :
    ¬ f.val ⊆ D.boundaryOwners := by
  intro hf
  have he : D.outerFaces = ∅ := Finset.card_eq_zero.mp hc
  have hm := (D.mem_outerFaces f).mpr hf
  rw [he] at hm
  exact Finset.notMem_empty _ hm

theorem interior_in_central_of_no_outside (hq : D.outsideCentral.card = 0)
    {i : Fin D.m} (hi : i ∈ interiorSites D.center) : i ∈ D.centralBlock := by
  by_contra hnot
  have he : D.outsideCentral = ∅ := Finset.card_eq_zero.mp hq
  have hm : i ∈ D.outsideCentral := Finset.mem_sdiff.mpr ⟨hi, hnot⟩
  rw [he] at hm
  exact Finset.notMem_empty _ hm

theorem no_outside_iff (hq : D.outsideCentral.card = 0) (i : Fin D.m) :
    i ∈ D.centralBlock ↔ i ∉ D.boundaryOwners := by
  constructor
  · intro hi
    exact mem_interiorSites.mp (D.centralBlock_interior hi)
  · intro hi
    exact D.interior_in_central_of_no_outside hq (mem_interiorSites.mpr hi)

theorem exterior_has_outer (hq : D.outsideCentral.card = 0) (f : D.Face)
    (hf : f ∈ D.exteriorFaces) : ∃ i ∈ f.val, i ∈ D.boundaryOwners := by
  by_contra! hn
  apply (D.mem_exteriorFaces f).mp hf
  intro i hi
  exact (D.no_outside_iff hq i).mpr (hn i hi)

theorem exterior_has_inner_of_zero_caps (hc : D.capCount = 0) (f : D.Face) :
    ∃ i ∈ f.val, i ∉ D.boundaryOwners := by
  by_contra! hn
  exact D.no_outer_face_of_zero_caps hc f hn

theorem unique_deep (hz : D.centralDeep.card = 1) :
    D.centralDeep = {D.centralRoot.val} := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz
  have hroot : D.centralRoot.val ∈ D.centralDeep := by
    rw [D.centralDeep_eq]
    exact D.centralRoot_deep
  rw [hi] at hroot
  have he := Finset.mem_singleton.mp hroot
  simpa only [← he] using hi

theorem unique_deep_radius (hz : D.centralDeep.card = 1)
    {i : Fin D.m} (hi : i ∈ D.centralDeep) : length (D.center i) ≤ D.rho := by
  rw [D.unique_deep hz] at hi
  have he := Finset.mem_singleton.mp hi
  subst i
  have h := cell_distance_le D.covering D.centralRoot_cell
  apply length_le_of_sq_le D.radius_nonneg
  simpa [sqDist, sqNorm] using h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
