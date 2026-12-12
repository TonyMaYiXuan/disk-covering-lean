module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.BoundaryFaces
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

/-!
Interior-edge incidence for the complete actual six-disk face family.  This
consumes a boundary cycle and the same normalized covering centers; it does
not assume a triangulation, an orientation, or a complete classification.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension

noncomputable section

/-- Distinct owners that meet at a unit boundary point are neighbors in the
same actual cyclic boundary.  The required size of the cycle is explicit;
the existing below-one-half lower bound on the number of arcs is unnecessary. -/
theorem shared_boundary_owners_are_neighbors
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : 2 ≤ C.count) (i j : Fin C.count) (hij : i ≠ j)
    {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers (C.owner i) p)
    (hj : VoronoiCell centers (C.owner j) p) :
    C.next i = j ∨ C.next j = i := by
  obtain ⟨k, hpk⟩ := C.shared_unit_point_is_switch h (C.owner_injective.ne hij) hp hi hj
  have hkOwners := boundary_switch_owners h (C.neighbor_labels_ne hcount k)
    (C.switch_unit k) (C.switch_cells k).1 (C.switch_cells k).2
  have hio := hkOwners (C.owner i) (by simpa only [hpk] using hi)
  have hjo := hkOwners (C.owner j) (by simpa only [hpk] using hj)
  rcases hio with hi0 | hi1 <;> rcases hjo with hj0 | hj1
  · exact False.elim (hij (C.owner_injective (hi0.trans hj0.symm)))
  · left
    rw [C.owner_injective hi0, C.owner_injective hj1]
  · right
    rw [C.owner_injective hj0, C.owner_injective hi1]
  · exact False.elim (hij (C.owner_injective (hi1.trans hj1.symm)))

/-- A non-boundary edge of an actual face has a second distinct actual
incident face.  The only alternative in the geometric extension theorem,
a unit-circle endpoint, is excluded using the real boundary cycle. -/
theorem interior_pair_has_second_actual_face
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : 2 ≤ C.count) (f : VoronoiFace centers)
    (i j : Fin C.count) (hij : i ≠ j)
    (hi : C.owner i ∈ f.val) (hj : C.owner j ∈ f.val)
    (hnotij : C.next i ≠ j) (hnotji : C.next j ≠ i) :
    ∃ g : VoronoiFace centers,
      g ≠ f ∧ C.owner i ∈ g.val ∧ C.owner j ∈ g.val := by
  rcases face_pair_boundary_or_second h f hi hj (C.owner_injective.ne hij) with
      ⟨p, hp, hpi, hpj⟩ | hsecond
  · rcases shared_boundary_owners_are_neighbors h C hcount i j hij hp hpi hpj with
        hadj | hadj
    · exact False.elim (hnotij hadj)
    · exact False.elim (hnotji hadj)
  · exact hsecond

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry
