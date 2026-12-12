module

public import DiskCovering.N10.Lower.Classification.ActualOuterFaces
public import DiskCovering.N10.Lower.Classification.Ear.EarGapIncidence
public import DiskCovering.Geometry.Radial.RadialFaceExtension
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-!
Central vertices across all actual surviving gaps.

For an ordinary surviving boundary edge, its genuine inner endpoint cannot
be an outer face: the complete ear classification forbids both possible ear
middles. Across a deleted ear, the diagonal has a second actual face by the
shared-edge extension theorem. Its endpoints are not adjacent on the real
boundary cycle, so that second endpoint is not on the unit circle. The full
outer-face family has only the one deleted ear on this diagonal; therefore
the second face contains the unique central label.

Every retained gap consequently has a real central triple point. The proof
does not assume a triangulated disk, a central fan table, or face existence.
-/

namespace DiskCovering.N10.Lower.Classification.ActualCentralGaps
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
open DiskCovering.N10.Lower.Classification.OuterFaceClassification
open Ear.EarDeletion
open Ear.EarGapIncidence
open DiskCovering.N10.Lower.Classification.ActualOuterFaces

noncomputable section

theorem outerLabel_ne_central {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (central : Fin 10)
    (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central) (i : Fin 9) :
    outerLabel C hcount i≠central :=
  (hlabels _).1 ((outerLabel_range C hcount _).2 ⟨i,rfl⟩)

theorem outerLabel_mem_image_iff {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (face : Finset (Fin 9)) (i : Fin 9) :
    outerLabel C hcount i∈face.image (outerLabel C hcount) ↔ i∈face := by
  classical
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    have heq := outerLabel_injective C hcount hji
    simpa only [heq] using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem noncentral_face_has_outer_row {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (central : Fin 10)
    (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (f : VoronoiFace centers) (hf : central∉f.val) :
    ∃ face∈outerFaces C hcount, face.image (outerLabel C hcount)=f.val := by
  apply (complete_actual_outer_family C hcount f.val).1
  refine ⟨f.prop,?_⟩
  intro j hj
  apply (hlabels j).2
  intro heq
  exact hf (by simpa only [heq] using hj)

theorem ordinary_gap_vertex_exists {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (l : Fin 9) (hl : l∉earMiddles (outerFaces C hcount))
    (hn : next l∉earMiddles (outerFaces C hcount)) :
    ∃ p, VoronoiCell centers central p ∧
      VoronoiCell centers (outerLabel C hcount l) p ∧
      VoronoiCell centers (outerLabel C hcount (next l)) p := by
  have hpair : outerLabel C hcount l≠outerLabel C hcount (next l) :=
    (outerLabel_injective C hcount).ne (Ne.symm (next_ne_self l))
  have hq0 : VoronoiCell centers (outerLabel C hcount l) (C.switch (cycleIndex C hcount l)) :=
    (C.switch_cells (cycleIndex C hcount l)).1
  have hq1 : VoronoiCell centers (outerLabel C hcount (next l)) (C.switch (cycleIndex C hcount l)) := by
    rw [outerLabel_next]
    exact (C.switch_cells (cycleIndex C hcount l)).2
  obtain ⟨p,k,_,hkl,hkn,hpl,hpn,hpk⟩ := boundary_switch_has_inner_triple h radius_coarse_bounds.2
    hpair (C.switch_unit (cycleIndex C hcount l)) hq0 hq1
  have hkc : k=central := by
    by_contra hnot
    obtain ⟨f,hrow,_⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
      hpair (Ne.symm hkn) (Ne.symm hkl) hpl hpn hpk
    have hfnot : central∉f.val := by
      rw [hrow]
      simp [Ne.symm (outerLabel_ne_central C hcount central hlabels l),
        Ne.symm (outerLabel_ne_central C hcount central hlabels (next l)),Ne.symm hnot]
    obtain ⟨face,hface,himage⟩ := noncentral_face_has_outer_row C hcount central hlabels f hfnot
    have hlface : l∈face := by
      apply (outerLabel_mem_image_iff C hcount face l).1
      rw [himage,hrow]
      simp
    have hnface : next l∈face := by
      apply (outerLabel_mem_image_iff C hcount face (next l)).1
      rw [himage,hrow]
      simp
    exact ordinary_pair_no_face (actual_outer_faces_geometry C hcount h) hl hn hface
      ⟨hlface,hnface⟩
  exact ⟨p,by simpa only [hkc] using hpk,hpl,hpn⟩

/-- The two endpoints of an actual ear diagonal cannot share any unit
boundary point: all such points are already switches of the real cycle. -/
theorem diagonal_no_unit_shared_point {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (l : Fin 9) :
    ¬ ∃ p, sqNorm p=1 ∧ VoronoiCell centers (outerLabel C hcount l) p ∧
      VoronoiCell centers (outerLabel C hcount (next (next l))) p := by
  rintro ⟨p,hp,hl,hnn⟩
  have hfinite := diagonal_endpoints_nonadjacent l
  have hidx : cycleIndex C hcount l≠cycleIndex C hcount (next (next l)) := by
    intro heq
    have hval : l.val = (next (next l)).val := by
      simpa only [cycleIndex] using congrArg Fin.val heq
    exact hfinite.1 (Fin.ext hval).symm
  have hcases := C.shared_unit_indices_adjacent h radius_coarse_bounds.2
    (cycleIndex C hcount l) (cycleIndex C hcount (next (next l))) hidx hp hl hnn
  rcases hcases with hforward | hback
  · rw [← cycleIndex_next C hcount l] at hforward
    have hval : (next l).val = (next (next l)).val := by
      simpa only [cycleIndex] using congrArg Fin.val hforward
    have heq : next l=next (next l) := Fin.ext hval
    exact hfinite.2.1 heq.symm
  · rw [← cycleIndex_next C hcount (next (next l))] at hback
    have hval : (next (next (next l))).val = l.val := by
      simpa only [cycleIndex] using congrArg Fin.val hback
    have heq : next (next (next l))=l := Fin.ext hval
    exact hfinite.2.2 heq

theorem ear_gap_vertex_exists {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (l : Fin 9) (hear : next l∈earMiddles (outerFaces C hcount)) :
    ∃ p, VoronoiCell centers central p ∧
      VoronoiCell centers (outerLabel C hcount l) p ∧
      VoronoiCell centers (outerLabel C hcount (next (next l))) p := by
  classical
  have hfamily := actual_outer_faces_geometry C hcount h
  have hearFace : earTriangle (next l)∈outerFaces C hcount :=
    diagonal_pair_face_exists hfamily hear
  let f : VoronoiFace centers :=
    ⟨(earTriangle (next l)).image (outerLabel C hcount),
      (mem_outerFaces C hcount _).1 hearFace⟩
  have hends := diagonal_endpoints_mem l
  have hlf : outerLabel C hcount l∈f.val :=
    Finset.mem_image.mpr ⟨l,hends.1,rfl⟩
  have hnnf : outerLabel C hcount (next (next l))∈f.val :=
    Finset.mem_image.mpr ⟨next (next l),hends.2,rfl⟩
  have hpair : outerLabel C hcount l≠outerLabel C hcount (next (next l)) :=
    (outerLabel_injective C hcount).ne (Ne.symm (diagonal_endpoints_nonadjacent l).1)
  rcases face_pair_boundary_or_second h f hlf hnnf hpair with hboundary | ⟨g,hgf,hlg,hnng⟩
  · exact False.elim (diagonal_no_unit_shared_point C hcount h l hboundary)
  · have hcg : central∈g.val := by
      by_contra hnot
      obtain ⟨face,hface,himage⟩ := noncentral_face_has_outer_row C hcount central hlabels g hnot
      have hlface : l∈face := by
        apply (outerLabel_mem_image_iff C hcount face l).1
        simpa only [himage] using hlg
      have hnnface : next (next l)∈face := by
        apply (outerLabel_mem_image_iff C hcount face (next (next l))).1
        simpa only [himage] using hnng
      have heq := diagonal_pair_unique_face hfamily hface hlface hnnface
      apply hgf
      apply Subtype.ext
      change g.val=(earTriangle (next l)).image (outerLabel C hcount)
      rw [← himage,heq]
    exact ⟨g.witness,g.witness_mem h.no_three_collinear central hcg,
      g.witness_mem h.no_three_collinear _ hlg,g.witness_mem h.no_three_collinear _ hnng⟩

/-- The central point for every gap of the actual ear-deleted cycle. -/
theorem central_gap_vertex_exists {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (l : Fin 9) (hl : l∉earMiddles (outerFaces C hcount)) :
    ∃ p, VoronoiCell centers central p ∧
      VoronoiCell centers (outerLabel C hcount l) p ∧
      VoronoiCell centers (outerLabel C hcount
        (skipNext (earMiddles (outerFaces C hcount)) l)) p := by
  classical
  by_cases he : next l∈earMiddles (outerFaces C hcount)
  · simpa only [skipNext,ite_eq_left he] using ear_gap_vertex_exists C hcount h central hlabels l he
  · simpa only [skipNext,ite_eq_right he] using ordinary_gap_vertex_exists C hcount h central hlabels l hl he

end
end DiskCovering.N10.Lower.Classification.ActualCentralGaps
