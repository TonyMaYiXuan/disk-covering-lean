module

public import DiskCovering.N16.Lower.Classification.BoundaryUnique
public import DiskCovering.N16.Lower.Classification.Euler
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- The unordered edges of the real cyclic boundary-owner sequence. -/
noncomputable def CyclicBoundaryOwnerWalk.boundaryEdges
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.image (fun a : Fin model.ownerEntrySequence.length =>
    {model.boundaryCycleSiteIndex a,
      model.boundaryCycleSiteIndex (model.nextEntryIndex a)})

theorem CyclicBoundaryOwnerWalk.boundaryEdges_card
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.boundaryEdges.card = model.ownerEntrySequence.length := by
  classical
  have hB : 3 ≤ model.ownerEntrySequence.length := by
    have := model.ownerEntrySequence_length_ge_eleven
    omega
  have hnext (a : Fin model.ownerEntrySequence.length) :
      model.nextEntryIndex a = cyclicSuccessor (by omega) a := by
    apply Fin.ext
    rfl
  have hinj : Function.Injective (fun a : Fin model.ownerEntrySequence.length =>
      ({model.boundaryCycleSiteIndex a,
        model.boundaryCycleSiteIndex (model.nextEntryIndex a)} : Finset (Fin m))) := by
    intro a b heq
    apply cyclic_owner_edge_unique hB model.boundaryCycleSiteIndex
      model.boundaryCycleSiteIndex_injective a b
    simpa only [← hnext a, ← hnext b] using heq
  simpa [boundaryEdges] using Finset.card_image_of_injective Finset.univ hinj

/-- Boundary edges are precisely pairs with an actual common point on the
unit circle. -/
theorem CyclicBoundaryOwnerWalk.pair_mem_boundaryEdges_iff
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) :
    ({i,j} : Finset (Fin m)) ∈ model.boundaryEdges ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p := by
  classical
  constructor
  · intro hmem
    obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hmem
    have hcycle := model.owner_cycle_tie hnoBoundary a
    let p := boundaryPoint (model.entryTurn a)
    have howners : ∀ l ∈ ({model.boundaryCycleSiteIndex a,
        model.boundaryCycleSiteIndex (model.nextEntryIndex a)} : Finset (Fin m)),
        VoronoiCell centers l p := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hcycle.2.1
      · exact hcycle.2.2
    rw [heq] at howners
    exact ⟨p, hcycle.1, howners i (by simp), howners j (by simp)⟩
  · rintro ⟨p, hp, hi, hj⟩
    obtain ⟨a, ha, _⟩ := model.boundary_pair_is_cycle_edge hnoBoundary hij hp hi hj
    apply Finset.mem_image.mpr
    exact ⟨a, Finset.mem_univ _, ha.symm⟩

theorem CyclicBoundaryOwnerWalk.boundaryEdges_subset_voronoiEdges
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.boundaryEdges ⊆ voronoiEdges centers := by
  classical
  intro e he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  exact (pair_mem_voronoiEdges_iff centers _ _).mpr
    (model.boundaryCycleIndex_step_edge a)

private theorem pair_faces_as_subset_filter {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) :
    (voronoiFaces centers).filter (fun f => ({i,j} : Finset (Fin m)) ⊆ f) =
      voronoiPairFaces centers i j := by
  classical
  ext f
  simp [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces, Finset.insert_subset_iff]

/-- The actual number of three-center faces is determined by the actual
number of sites and boundary-owner edges. -/
theorem CyclicBoundaryOwnerWalk.actual_face_euler
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (voronoiFaces centers).card + model.ownerEntrySequence.length + 2 = 2*m := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt model.count_positive⟩
  have hedge : ∀ e ∈ voronoiEdges centers, e.card = 2 := by
    intro e he
    exact ((mem_voronoiEdges_iff centers e).mp he).1
  have hface : ∀ f ∈ voronoiFaces centers, f.card = 3 := by
    intro f hf
    exact ((mem_voronoiFaces_iff centers f).mp hf).1
  have hpair : ∀ f ∈ voronoiFaces centers, ∀ e, e ⊆ f → e.card = 2 →
      e ∈ voronoiEdges centers := by
    intro f hf e hef hecard
    obtain ⟨_, p, hp⟩ := (mem_voronoiFaces_iff centers f).mp hf
    exact (mem_voronoiEdges_iff centers e).mpr
      ⟨hecard, p, fun i hi => hp i (hef hi)⟩
  have hboundary := model.boundaryEdges_subset_voronoiEdges
  have hinc : ∀ e ∈ voronoiEdges centers,
      ((voronoiFaces centers).filter (fun f => e ⊆ f)).card =
        if e ∈ model.boundaryEdges then 1 else 2 := by
    intro e he
    obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp (hedge e he)
    subst e
    rw [pair_faces_as_subset_filter]
    by_cases hb : ({i,j} : Finset (Fin m)) ∈ model.boundaryEdges
    · obtain ⟨p, hp, hi, hj⟩ :=
        (model.pair_mem_boundaryEdges_iff hnoBoundary hij).mp hb
      simp only [hb, ite_true]
      exact model.boundary_pair_faces_eq_one hnoThree hnoFour hnoBoundary hij hp hi hj
    · have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
        intro p hp hpair
        exact hb ((model.pair_mem_boundaryEdges_iff hnoBoundary hij).mpr
          ⟨p, hp, hpair.1, hpair.2⟩)
      have hadj := (pair_mem_voronoiEdges_iff centers i j).mp he
      simp only [hb, ite_false]
      exact pair_faces_eq_two_of_no_boundary centers model.centers_injective
        model.centers_in_disk hnoThree hnoFour hnoBoundary hij hadj.2 hnot
  have heuler := voronoi_dual_euler centers model.centers_in_disk hnoFour
  have hcount := Geometry.FiniteComplex.FiniteFaceCount.face_count_from_euler m (voronoiEdges centers)
    (voronoiFaces centers) model.boundaryEdges hedge hface hpair hboundary hinc heuler
  simpa [model.boundaryEdges_card] using hcount

end DiskCovering.N16.Lower.Classification
