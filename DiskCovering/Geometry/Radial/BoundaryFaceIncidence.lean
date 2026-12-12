module

public import DiskCovering.Geometry.Radial.RadialBoundaryVertices

@[expose] public section

/-!
Unique actual face at a boundary edge.

The face family is the existing full voronoiFaces extraction. The proof
uses its real witnesses and the complete shared Voronoi segment. A unit
boundary switch occupies one endpoint; every three-owner witness must be
the other endpoint. Thus boundary-edge incidence is derived from the actual
cover and is not supplied as an abstract triangulated-disk assumption.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiFace face_exists_third_label pair_shared_edge_strict_interior_has_exactly_two_owners shared_pair_cell_is_segment triple_voronoi_tie_is_trivalent_interior)
open DiskCovering.Geometry.Basic (blend blend_sqNorm sqDist_pos sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
noncomputable section

private theorem blend_self (a : ℝ) (p : Point) : blend a p p = p := by
  apply Prod.ext <;> dsimp [blend] <;> ring

private theorem unit_blend_endpoint {A B q : Point} {t : ℝ}
    (hA : sqNorm A ≤ 1) (hB : sqNorm B ≤ 1) (hAB : A ≠ B)
    (hq : sqNorm q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrep : q = blend t A B) : q = A ∨ q = B := by
  by_cases htZero : t = 0
  · right
    simpa [htZero, blend] using hrep
  by_cases htOne : t = 1
  · left
    simpa [htOne, blend] using hrep
  have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htZero)
  have htl : t < 1 := lt_of_le_of_ne ht1 htOne
  have hD : 0 < sqDist A B := sqDist_pos hAB
  have hpenalty : 0 < t*(1-t)*sqDist A B := by positivity
  have hAw := mul_le_mul_of_nonneg_left hA ht0
  have hBw := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht1)
  have hid := blend_sqNorm t A B
  rw [← hrep, hq] at hid
  exfalso
  nlinarith

/-- Any two faces of the complete actual face set containing an actual
boundary pair are the same face. -/
theorem boundary_pair_face_unique {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i j : Fin n} (hij : i ≠ j)
    {q : Point} (hq : sqNorm q = 1)
    (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q)
    (f g : VoronoiFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) : f = g := by
  have faceInside (F : VoronoiFace centers) (hiF : i ∈ F.val) (hjF : j ∈ F.val) :
      sqNorm F.witness < 1 := by
    obtain ⟨k, hk, hki, hkj⟩ := face_exists_third_label F i j
    exact (triple_voronoi_tie_is_trivalent_interior centers h.no_three_collinear
      h.no_four_cocircular h.no_boundary_circumcenter hij (Ne.symm hkj) (Ne.symm hki)
      (F.witness_mem h.no_three_collinear i hiF)
      (F.witness_mem h.no_three_collinear j hjF)
      (F.witness_mem h.no_three_collinear k hk)).1
  have hfne : f.witness ≠ q := by
    intro heq
    have hin := faceInside f hif hjf
    rw [heq, hq] at hin
    linarith
  have hgne : g.witness ≠ q := by
    intro heq
    have hin := faceInside g hig hjg
    rw [heq, hq] at hin
    linarith
  obtain ⟨A, B, hAi, hAj, hBi, hBj, hsegment⟩ :=
    shared_pair_cell_is_segment centers h.distinct hij ⟨q, hqi, hqj⟩
  obtain ⟨t, ht0, ht1, hqrep⟩ := (hsegment q).1 ⟨hqi, hqj⟩
  have hAB : A ≠ B := by
    intro heq
    obtain ⟨u, _, _, hfrep⟩ := (hsegment f.witness).1
      ⟨f.witness_mem h.no_three_collinear i hif,
        f.witness_mem h.no_three_collinear j hjf⟩
    rw [heq, blend_self] at hfrep hqrep
    exact hfne (hfrep.trans hqrep.symm)
  have hqEnds : q = A ∨ q = B := unit_blend_endpoint
    ((unitDisk_iff A).mp hAi.1) ((unitDisk_iff B).mp hBi.1)
    hAB hq ht0 ht1 hqrep
  have faceEndpoint (F : VoronoiFace centers) (hiF : i ∈ F.val) (hjF : j ∈ F.val) :
      F.witness = A ∨ F.witness = B := by
    have hFi := F.witness_mem h.no_three_collinear i hiF
    have hFj := F.witness_mem h.no_three_collinear j hjF
    obtain ⟨u, hu0, hu1, hrep⟩ := (hsegment F.witness).1 ⟨hFi, hFj⟩
    by_cases huZero : u = 0
    · right
      simpa [huZero, blend] using hrep
    by_cases huOne : u = 1
    · left
      simpa [huOne, blend] using hrep
    have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huZero)
    have hul : u < 1 := lt_of_le_of_ne hu1 huOne
    obtain ⟨k, hk, hki, hkj⟩ := face_exists_third_label F i j
    have hFk := F.witness_mem h.no_three_collinear k hk
    rw [hrep] at hFk
    have howners := (pair_shared_edge_strict_interior_has_exactly_two_owners
      centers h.no_three_collinear hij hAB hAi hAj hBi hBj hup hul).2.2
    rcases howners k hFk with heq | heq
    · exact (hki heq).elim
    · exact (hkj heq).elim
  have hpoint : f.witness = g.witness := by
    rcases faceEndpoint f hif hjf with hfA | hfB
    · rcases faceEndpoint g hig hjg with hgA | hgB
      · exact hfA.trans hgA.symm
      · rcases hqEnds with hqA | hqB
        · exact (hfne (hfA.trans hqA.symm)).elim
        · exact (hgne (hgB.trans hqB.symm)).elim
    · rcases faceEndpoint g hig hjg with hgA | hgB
      · rcases hqEnds with hqA | hqB
        · exact (hgne (hgA.trans hqA.symm)).elim
        · exact (hfne (hfB.trans hqB.symm)).elim
      · exact hfB.trans hgB.symm
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective h.no_three_collinear h.no_four_cocircular
    h.no_boundary_circumcenter hpoint

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
