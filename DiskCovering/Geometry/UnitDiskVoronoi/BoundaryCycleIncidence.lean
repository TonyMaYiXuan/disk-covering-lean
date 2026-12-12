module

public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.UnitDiskVoronoi.PairIncidence
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount

@[expose] public section

/-!
# Incidences of the actual simple boundary cycle

The boundary pairs are exactly the adjacent pairs of the extracted owner
cycle, and exactly the pairs with a common point on the target circle.
Each such edge has one actual face; every other actual edge has two.
Euler and incidence counting therefore determine the actual number of faces.
All statements are independent of any case number or topology catalog.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)
open DiskCovering.Geometry.Basic (sqNorm unitDisk_iff)

open Radial.RadialNormalization
open Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
open Radial.UnitDiskVoronoi.RadialCycleNeighbors
open Radial.UnitDiskVoronoi.BoundaryFaceIncidence

noncomputable section

variable {n : ℕ} {centers : Fin n → Point} {R : ℝ}

def BoundaryCycle.boundaryEdge (C : BoundaryCycle centers) (i : Fin C.count) :
    Finset (Fin n) := {C.owner i, C.owner (C.next i)}

def BoundaryCycle.boundaryEdges (C : BoundaryCycle centers) : Finset (Finset (Fin n)) :=
  Finset.univ.image (BoundaryCycle.boundaryEdge C)

theorem BoundaryCycle.boundaryEdge_injective (C : BoundaryCycle centers)
    (hB : 3 ≤ C.count) : Function.Injective (BoundaryCycle.boundaryEdge C) := by
  classical
  intro a b hab
  have ha : C.owner a ∈ (BoundaryCycle.boundaryEdge C) b := by rw [← hab]; simp [BoundaryCycle.boundaryEdge]
  have hn : C.owner (C.next a) ∈ (BoundaryCycle.boundaryEdge C) b := by
    rw [← hab]
    simp [BoundaryCycle.boundaryEdge]
  simp only [BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton] at ha hn
  rcases ha with ha | ha
  · exact C.owner_injective ha
  · have heq : a = C.next b := C.owner_injective ha
    rcases hn with hn | hn
    · have hn' : C.next a = b := C.owner_injective hn
      have hcycle : C.next (C.next a) = a := by rw [hn', ← heq]
      exact (C.next_next_ne_self hB a hcycle).elim
    · have hcycle : C.next a = a := (C.owner_injective hn).trans heq.symm
      exact (C.next_ne_self (by omega) a hcycle).elim

theorem BoundaryCycle.boundaryEdges_card (C : BoundaryCycle centers)
    (hB : 3 ≤ C.count) : (BoundaryCycle.boundaryEdges C).card = C.count := by
  classical
  simp only [BoundaryCycle.boundaryEdges,
    Finset.card_image_of_injective _ ((BoundaryCycle.boundaryEdge_injective C) hB),
    Finset.card_univ, Fintype.card_fin]

theorem BoundaryCycle.boundaryEdge_adjacent (C : BoundaryCycle centers)
    (hB : 2 ≤ C.count) (i : Fin C.count) :
    voronoiDualGraph centers (C.owner i) (C.owner (C.next i)) :=
  ⟨C.neighbor_labels_ne hB i, C.switch i, (C.switch_cells i).1, (C.switch_cells i).2⟩

theorem BoundaryCycle.boundaryEdges_subset (C : BoundaryCycle centers)
    (hB : 2 ≤ C.count) : (BoundaryCycle.boundaryEdges C) ⊆ voronoiEdges centers := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (pair_mem_voronoiEdges_iff centers _ _).2 ((BoundaryCycle.boundaryEdge_adjacent C) hB i)

/-- Completeness is over all actual circle contacts, including the seam. -/
theorem BoundaryCycle.pair_mem_boundaryEdges_iff (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2)
    {i j : Fin n} (hij : i ≠ j) :
    ({i,j} : Finset (Fin n)) ∈ (BoundaryCycle.boundaryEdges C) ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p := by
  classical
  have hB := C.seven_le_count h hR
  constructor
  · intro he
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp he
    have howners : ∀ l ∈ (BoundaryCycle.boundaryEdge C) k, VoronoiCell centers l (C.switch k) := by
      intro l hl
      simp only [BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact (C.switch_cells k).1
      · exact (C.switch_cells k).2
    rw [heq] at howners
    exact ⟨C.switch k, C.switch_unit k, howners i (by simp), howners j (by simp)⟩
  · rintro ⟨p, hp, hi, hj⟩
    obtain ⟨k, hpk⟩ := C.shared_unit_point_is_switch h hij hp hi hj
    have howners := boundary_switch_owners h (C.neighbor_labels_ne (by omega) k)
      (C.switch_unit k) (C.switch_cells k).1 (C.switch_cells k).2
    have hi' := howners i (by simpa only [hpk] using hi)
    have hj' := howners j (by simpa only [hpk] using hj)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact (hij rfl).elim
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by
        simp only [BoundaryCycle.boundaryEdge, Finset.pair_comm]⟩
    · exact (hij rfl).elim

theorem boundary_pair_faces_eq_one
    (h : NormalizedCover centers R) (hR : R < 1/2)
    {i j : Fin n} (hij : i ≠ j) {p : Point}
    (hp : sqNorm p = 1) (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card = 1 := by
  classical
  obtain ⟨q, k, _, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple h hR hij hp hi hj
  obtain ⟨f, hface, _⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    hij (Ne.symm hkj) (Ne.symm hki) hqi hqj hqk
  have hf : f.val ∈ voronoiPairFaces centers i j := by
    have hif : i ∈ f.val := by rw [hface]; simp
    have hjf : j ∈ f.val := by rw [hface]; simp
    simp [voronoiPairFaces, f.prop, hif, hjf]
  have hpositive : 0 < (voronoiPairFaces centers i j).card := Finset.card_pos.mpr ⟨f.val, hf⟩
  have hcenters : ∀ l, inUnitDisk (centers l) := by
    intro l
    apply (unitDisk_iff _).2
    nlinarith [h.radial_wall l, sq_nonneg R]
  have hupper := pair_faces_le_one_of_boundary centers h.distinct hcenters
    h.no_three_collinear h.no_four_cocircular h.no_boundary_circumcenter hij hp hi hj
  omega

private theorem pair_faces_subset_filter (i j : Fin n) :
    (voronoiFaces centers).filter (fun f => ({i,j} : Finset (Fin n)) ⊆ f) =
      voronoiPairFaces centers i j := by
  classical
  ext f
  simp [voronoiPairFaces, Finset.insert_subset_iff]

/-- The incidence equation is derived for every edge of the actual dual. -/
theorem BoundaryCycle.face_incidence (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2)
    (e : Finset (Fin n)) (he : e ∈ voronoiEdges centers) :
    ((voronoiFaces centers).filter (fun f => e ⊆ f)).card =
      if e ∈ (BoundaryCycle.boundaryEdges C) then 1 else 2 := by
  classical
  have hcenters : ∀ l, inUnitDisk (centers l) := by
    intro l
    apply (unitDisk_iff _).2
    nlinarith [h.radial_wall l, sq_nonneg R]
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
    ((mem_voronoiEdges_iff centers e).1 he).1
  rw [pair_faces_subset_filter]
  by_cases hb : ({i,j} : Finset (Fin n)) ∈ (BoundaryCycle.boundaryEdges C)
  · obtain ⟨p, hp, hi, hj⟩ := ((BoundaryCycle.pair_mem_boundaryEdges_iff C) h hR hij).1 hb
    simpa only [hb, ite_true] using boundary_pair_faces_eq_one h hR hij hp hi hj
  · have hnot : ∀ p, sqNorm p = 1 →
        ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
      intro p hp hpair
      exact hb (((BoundaryCycle.pair_mem_boundaryEdges_iff C) h hR hij).2 ⟨p,hp,hpair.1,hpair.2⟩)
    have hadj := (pair_mem_voronoiEdges_iff centers i j).1 he
    simpa only [hb, ite_false] using pair_faces_eq_two_of_no_boundary centers
      h.distinct hcenters h.no_three_collinear h.no_four_cocircular
      h.no_boundary_circumcenter hij hadj.2 hnot

/-- Every actual graph edge belongs to at least one actual face. -/
theorem BoundaryCycle.edge_has_face (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2)
    (e : Finset (Fin n)) (he : e ∈ voronoiEdges centers) :
    ∃ f : VoronoiFace centers, e ⊆ f.val := by
  classical
  have hc := (BoundaryCycle.face_incidence C) h hR e he
  have hpos : 0 < ((voronoiFaces centers).filter (fun f => e ⊆ f)).card := by
    rw [hc]
    split_ifs <;> omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨f, (Finset.mem_filter.mp hf).1⟩, (Finset.mem_filter.mp hf).2⟩

/-- Euler plus actual edge incidences yields `F = 2*N-B-2`. -/
theorem BoundaryCycle.face_count (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2) :
    (voronoiFaces centers).card + C.count + 2 = 2 * n := by
  classical
  have hB := C.seven_le_count h hR
  have hn : n ≠ 0 := by
    intro heq
    subst n
    exact Fin.elim0 (C.owner ⟨0,C.count_pos⟩)
  let : NeZero n := ⟨hn⟩
  have hcenters : ∀ l, inUnitDisk (centers l) := by
    intro l
    apply (unitDisk_iff _).2
    nlinarith [h.radial_wall l, sq_nonneg R]
  have hedge : ∀ e ∈ voronoiEdges centers, e.card = 2 := by
    intro e he
    exact ((mem_voronoiEdges_iff centers e).1 he).1
  have hface : ∀ f ∈ voronoiFaces centers, f.card = 3 := by
    intro f hf
    exact ((mem_voronoiFaces_iff centers f).1 hf).1
  have hpair : ∀ f ∈ voronoiFaces centers, ∀ e,
      e ⊆ f → e.card = 2 → e ∈ voronoiEdges centers := by
    intro f hf e hef hecard
    obtain ⟨_, p, hp⟩ := (mem_voronoiFaces_iff centers f).1 hf
    exact (mem_voronoiEdges_iff centers e).2
      ⟨hecard, p, fun i hi => hp i (hef hi)⟩
  have hresult := FiniteComplex.FiniteFaceCount.face_count_from_euler n (voronoiEdges centers)
    (voronoiFaces centers) (BoundaryCycle.boundaryEdges C) hedge hface hpair
    ((BoundaryCycle.boundaryEdges_subset C) (by omega)) ((BoundaryCycle.face_incidence C) h hR)
    (voronoi_dual_euler centers hcenters h.no_four_cocircular)
  simpa only [(BoundaryCycle.boundaryEdges_card C) (by omega)] using hresult


end
end DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle
