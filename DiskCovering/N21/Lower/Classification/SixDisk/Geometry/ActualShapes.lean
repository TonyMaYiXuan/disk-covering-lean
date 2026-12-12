module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.FaceCount
public import DiskCovering.Geometry.SixDisk.RodModel

@[expose] public section

/-!
Transport the complete actual Voronoi face family along the six genuine
boundary owners, and classify that same family.  The three finite types are
necessary structural conditions, not geometric lower-bound exclusions.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

open DiskCovering.Geometry.SixDisk

noncomputable section

theorem cycleFaces_card {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : C.count = 6) : (cycleFaces C hcount).card = 4 := by
  simpa [cycleFaces] using actual_faces_card_eq_four h C hcount

theorem cycleFaces_triangles {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) : ∀ f ∈ cycleFaces C hcount, f.card = 3 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hf
  simpa [Equiv.finsetCongr_apply] using ((mem_voronoiFaces_iff centers g).mp hg).1

theorem cycleFaces_pairDegree {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i j : Fin 6) :
    DiskCovering.Geometry.SixDisk.FiniteShapes.pairDegree (cycleFaces C hcount) i j =
      (voronoiPairFaces centers (cycleLabelEquiv C hcount i)
        (cycleLabelEquiv C hcount j)).card := by
  classical
  simp only [DiskCovering.Geometry.SixDisk.FiniteShapes.pairDegree, cycleFaces, Finset.filter_map, Finset.card_map,
    Function.comp_def, Equiv.toEmbedding_apply, Equiv.finsetCongr_apply,
    Finset.mem_map_equiv, Equiv.symm_symm, voronoiPairFaces]

theorem cycleFaces_compatible {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : C.count = 6) : DiskCovering.Geometry.SixDisk.FiniteShapes.Compatible (cycleFaces C hcount) := by
  classical
  have htwo : 2 ≤ C.count := by omega
  constructor
  · intro i
    rw [cycleFaces_pairDegree, cycleLabelEquiv_apply, cycleLabelEquiv_apply,
      cast_next C hcount i]
    exact boundary_pair_faces_card_one h (C.neighbor_labels_ne htwo _)
      (C.switch_unit _) (C.switch_cells _).1 (C.switch_cells _).2
  · intro i j hij hnotij hnotji
    rw [cycleFaces_pairDegree]
    have hij' : cycleLabelEquiv C hcount i ≠ cycleLabelEquiv C hcount j :=
      (cycleLabelEquiv C hcount).injective.ne hij
    have hnot : ∀ p, sqNorm p = 1 →
        ¬ (VoronoiCell centers (cycleLabelEquiv C hcount i) p ∧
           VoronoiCell centers (cycleLabelEquiv C hcount j) p) := by
      intro p hp hcells
      have hindex : Fin.cast hcount.symm i ≠ Fin.cast hcount.symm j :=
        (Fin.cast_injective hcount.symm).ne hij
      have hneighbor := shared_boundary_owners_are_neighbors h C htwo
        (Fin.cast hcount.symm i) (Fin.cast hcount.symm j) hindex hp
        (by simpa [cycleLabelEquiv_apply] using hcells.1)
        (by simpa [cycleLabelEquiv_apply] using hcells.2)
      rcases hneighbor with hnext | hnext
      · have heq : i + 1 = j := Fin.cast_injective hcount.symm (by rw [cast_next C hcount i, hnext])
        exact hnotij heq.symm
      · have heq : j + 1 = i := Fin.cast_injective hcount.symm (by rw [cast_next C hcount j, hnext])
        exact hnotji heq.symm
    by_cases hne : ∃ p, VoronoiCell centers (cycleLabelEquiv C hcount i) p ∧
        VoronoiCell centers (cycleLabelEquiv C hcount j) p
    · exact Or.inr (interior_pair_faces_card_two h hij' hne hnot)
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf, hi, hj⟩ := Finset.mem_filter.mp hf
      obtain ⟨_, p, hp⟩ := (mem_voronoiFaces_iff centers f).mp hf
      exact hne ⟨p, hp _ hi, hp _ hj⟩

/-- The complete actual face set, in its actual cyclic owner coordinates,
is one of the three four-triangle types up to rotation and reversal. -/
theorem actual_faces_three_types {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : C.count = 6) : DiskCovering.Geometry.SixDisk.FiniteShapes.ThreeTypes (cycleFaces C hcount) :=
  DiskCovering.Geometry.SixDisk.FiniteShapes.classify _ (cycleFaces_card h C hcount)
    (cycleFaces_triangles C hcount) (cycleFaces_compatible h C hcount)

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry
