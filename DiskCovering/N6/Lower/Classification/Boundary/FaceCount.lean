module

public import DiskCovering.N6.Lower.Classification.Boundary.FaceIncidence
public import DiskCovering.N6.Lower.Classification.ActualEuler
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount

@[expose] public section

/-!
Count the complete actual three-owner Voronoi face family for a normalized
six-disk cover.  The Euler relation is obtained from the same clipped convex
cells; boundary and interior incidence are derived from their real witnesses.
No abstract triangulated-disc hypothesis is used.
-/

namespace DiskCovering.N6.Lower.Classification.Boundary
open Root (a b radius)
open Geometry.Basic (sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension

noncomputable section

def actualBoundaryEdges {centers : Fin 6 → Point} (C : BoundaryCycle centers) :
    Finset (Finset (Fin 6)) := by
  classical
  exact Finset.univ.image (fun i : Fin C.count => {C.owner i, C.owner (C.next i)})

private theorem actualBoundaryEdge_injective {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : 3 ≤ C.count) :
    Function.Injective (fun i : Fin C.count =>
      ({C.owner i, C.owner (C.next i)} : Finset (Fin 6))) := by
  classical
  intro a b heq
  change ({C.owner a, C.owner (C.next a)} : Finset (Fin 6)) =
    {C.owner b, C.owner (C.next b)} at heq
  have ha : C.owner a ∈ ({C.owner b, C.owner (C.next b)} : Finset (Fin 6)) := by
    rw [← heq]
    simp
  have hn : C.owner (C.next a) ∈ ({C.owner b, C.owner (C.next b)} : Finset (Fin 6)) := by
    rw [← heq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hn
  rcases ha with hab | hab
  · exact C.owner_injective hab
  · have hi : a = C.next b := C.owner_injective hab
    rcases hn with hnb | hnb
    · have hnext : C.next a = b := C.owner_injective hnb
      have hcycle : C.next (C.next a) = a := by rw [hnext, ← hi]
      exact False.elim (C.next_next_ne_self hcount a hcycle)
    · have hnext : C.next a = a := (C.owner_injective hnb).trans hi.symm
      exact False.elim (C.next_ne_self (by omega) a hnext)

theorem actualBoundaryEdges_card {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : 3 ≤ C.count) :
    (actualBoundaryEdges C).card = C.count := by
  classical
  simpa [actualBoundaryEdges] using
    Finset.card_image_of_injective Finset.univ (actualBoundaryEdge_injective C hcount)

/-- A pair is an edge of the real owner cycle exactly when its two cells
share a point on the unit boundary. -/
theorem actualBoundaryEdges_pair_iff {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : 2 ≤ C.count) {i j : Fin 6} (hij : i ≠ j) :
    ({i,j} : Finset (Fin 6)) ∈ actualBoundaryEdges C ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p := by
  classical
  constructor
  · intro hmem
    obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hmem
    have howners : ∀ l ∈ ({C.owner a, C.owner (C.next a)} : Finset (Fin 6)),
        VoronoiCell centers l (C.switch a) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact (C.switch_cells a).1
      · exact (C.switch_cells a).2
    rw [heq] at howners
    exact ⟨C.switch a, C.switch_unit a, howners i (by simp), howners j (by simp)⟩
  · rintro ⟨p, hp, hi, hj⟩
    obtain ⟨a, hpa⟩ := C.shared_unit_point_is_switch h hij hp hi hj
    have howners := boundary_switch_owners h (C.neighbor_labels_ne hcount a)
      (C.switch_unit a) (C.switch_cells a).1 (C.switch_cells a).2
    have hi' := howners i (by simpa only [hpa] using hi)
    have hj' := howners j (by simpa only [hpa] using hj)
    have heq : ({i,j} : Finset (Fin 6)) = {C.owner a, C.owner (C.next a)} := by
      rcases hi' with hi0 | hi1 <;> rcases hj' with hj0 | hj1
      · exact False.elim (hij (hi0.trans hj0.symm))
      · simp [hi0, hj1]
      · simp [hi1, hj0, Finset.pair_comm]
      · exact False.elim (hij (hi1.trans hj1.symm))
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq.symm⟩

theorem actualBoundaryEdges_subset {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : 2 ≤ C.count) :
    actualBoundaryEdges C ⊆ Geometry.UnitDiskVoronoi.voronoiEdges centers := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff centers _ _).mpr
    ⟨C.neighbor_labels_ne hcount i, C.switch i, (C.switch_cells i).1, (C.switch_cells i).2⟩

theorem pair_faces_as_subset_filter {centers : Fin 6 → Point}
    (i j : Fin 6) :
    (voronoiFaces centers).filter (fun f => ({i,j} : Finset (Fin 6)) ⊆ f) =
      voronoiPairFaces centers i j := by
  classical
  ext f
  simp [voronoiPairFaces, Finset.insert_subset_iff]

theorem boundary_pair_faces_card_one {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) {i j : Fin 6} (hij : i ≠ j)
    {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card = 1 := by
  classical
  obtain ⟨q, k, hq, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple h hij hp hi hj
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    hij (Ne.symm hkj) (Ne.symm hki) hqi hqj hqk
  have hfi : i ∈ f.val := by rw [hf]; simp
  have hfj : j ∈ f.val := by rw [hf]; simp
  have hmem : f.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, f.prop, hfi, hfj]
  have hpos : 0 < (voronoiPairFaces centers i j).card := Finset.card_pos.mpr ⟨f.val,hmem⟩
  have hle : (voronoiPairFaces centers i j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    let F : VoronoiFace centers := ⟨a,ha'.1⟩
    let G : VoronoiFace centers := ⟨b,hb'.1⟩
    have heq := boundary_pair_face_unique h hij hp hi hj F G
      ha'.2.1 ha'.2.2 hb'.2.1 hb'.2.2
    exact congrArg Subtype.val heq
  omega

theorem interior_pair_faces_card_two {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) {i j : Fin 6} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p)
    (hnot : ∀ p, sqNorm p = 1 → ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p)) :
    (voronoiPairFaces centers i j).card = 2 := by
  classical
  obtain ⟨pmin, pmax, hmini, hminj, hminKind, hmaxi, hmaxj, hmaxKind⟩ :=
    shared_pair_cell_extrema_are_boundary_or_face centers h.distinct h.no_three_collinear hij hne
  obtain ⟨f, hfi, hfj, _⟩ : ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin := by
    rcases hminKind with hbd | hf
    · exact False.elim (hnot pmin hbd ⟨hmini,hminj⟩)
    · exact hf
  obtain ⟨g, hgf, hgi, hgj⟩ : ∃ g : VoronoiFace centers,
      g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
    rcases face_pair_boundary_or_second h f hfi hfj hij with ⟨p,hp,hpi,hpj⟩ | hg
    · exact False.elim (hnot p hp ⟨hpi,hpj⟩)
    · exact hg
  have hfmem : f.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, f.prop, hfi, hfj]
  have hgmem : g.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, g.prop, hgi, hgj]
  have hfg : f.val ≠ g.val := by
    intro heq
    exact hgf (Subtype.ext heq).symm
  have hlower : 1 < (voronoiPairFaces centers i j).card :=
    Finset.one_lt_card.mpr ⟨f.val,hfmem,g.val,hgmem,hfg⟩
  have hupper := voronoiPairFaces_card_le_two centers h.distinct h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter hij
  omega

/-- There are exactly four real three-cell faces in a normalized six-disk
cover whose real boundary cycle has all six owners. -/
theorem actual_faces_card_eq_four {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) : (voronoiFaces centers).card = 4 := by
  classical
  have htwo : 2 ≤ C.count := by omega
  have hthree : 3 ≤ C.count := by omega
  have hcenters : ∀ i, inUnitDisk (centers i) := by
    intro i
    apply (unitDisk_iff (centers i)).mpr
    nlinarith [h.radial_wall i, sq_nonneg radius]
  have hedge : ∀ e ∈ Geometry.UnitDiskVoronoi.voronoiEdges centers, e.card = 2 := by
    intro e he
    exact ((Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff centers e).mp he).1
  have hface : ∀ f ∈ voronoiFaces centers, f.card = 3 := by
    intro f hf
    exact ((mem_voronoiFaces_iff centers f).mp hf).1
  have hpair : ∀ f ∈ voronoiFaces centers, ∀ e, e ⊆ f → e.card = 2 →
      e ∈ Geometry.UnitDiskVoronoi.voronoiEdges centers := by
    intro f hf e hef hecard
    obtain ⟨_, p, hp⟩ := (mem_voronoiFaces_iff centers f).mp hf
    exact (Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff centers e).mpr
      ⟨hecard, p, fun i hi => hp i (hef hi)⟩
  have hboundary := actualBoundaryEdges_subset C htwo
  have hinc : ∀ e ∈ Geometry.UnitDiskVoronoi.voronoiEdges centers,
      ((voronoiFaces centers).filter (fun f => e ⊆ f)).card =
        if e ∈ actualBoundaryEdges C then 1 else 2 := by
    intro e he
    obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp (hedge e he)
    subst e
    rw [pair_faces_as_subset_filter]
    by_cases hb : ({i,j} : Finset (Fin 6)) ∈ actualBoundaryEdges C
    · obtain ⟨p, hp, hi, hj⟩ := (actualBoundaryEdges_pair_iff h C htwo hij).mp hb
      simp only [hb, ite_true]
      exact boundary_pair_faces_card_one h hij hp hi hj
    · have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
        intro p hp hcells
        exact hb ((actualBoundaryEdges_pair_iff h C htwo hij).mpr
          ⟨p,hp,hcells.1,hcells.2⟩)
      have hadj := (Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff centers i j).mp he
      simp only [hb, ite_false]
      exact interior_pair_faces_card_two h hij hadj.2 hnot
  have heuler := Geometry.UnitDiskVoronoi.voronoi_dual_euler centers hcenters h.no_four_cocircular
  have htotal := Geometry.FiniteComplex.FiniteFaceCount.face_count_from_euler 6 (Geometry.UnitDiskVoronoi.voronoiEdges centers)
    (voronoiFaces centers) (actualBoundaryEdges C) hedge hface hpair hboundary hinc heuler
  have hbcard := actualBoundaryEdges_card C hthree
  omega

end
end DiskCovering.N6.Lower.Classification.Boundary
