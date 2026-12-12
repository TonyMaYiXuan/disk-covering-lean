module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanFive
public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanEdges
public import DiskCovering.Geometry.UnitDiskVoronoi.InnerFaceSlots
public import DiskCovering.N16.Lower.Classification.InnerSmallCycle

@[expose] public section

/-! Bind finite four- and five-site fan checks to the selected real III cycle. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

/-- Once the owner cycle and the selected inner cycle exhaust the actual
center count, every non-boundary center occurs on that same inner cycle. -/
theorem CyclicBoundaryOwnerWalk.inner_cycle_covers_sites
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
      (actualDirectedBoundary (innerVoronoiFaces centers)))
    (hsize : model.ownerEntrySequence.length + c.length = m)
    (hinner : ∀ i, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q) :
    ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, c.vertex i = v := by
  classical
  let O : Finset (Fin m) := Finset.univ.image model.boundaryCycleSiteIndex
  let C : Finset (Fin m) := Finset.univ.image c.vertex
  have hdisj : Disjoint O C := by
    apply Finset.disjoint_left.mpr
    intro v hvO hvC
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvO
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvC
    have heq : c.vertex i = model.boundaryCycleSiteIndex j := hi.trans hj.symm
    have htie := model.owner_cycle_tie hnoBoundary j
    have hcell : VoronoiCell centers (c.vertex i) (boundaryPoint (model.entryTurn j)) := by
      rw [heq]
      exact htie.2.1
    exact hinner i ⟨_, htie.1, hcell⟩
  have hO : O.card = model.ownerEntrySequence.length := by
    simpa [O] using Finset.card_image_of_injective Finset.univ
      model.boundaryCycleSiteIndex_injective
  have hC : C.card = c.length := by
    simpa [C] using Finset.card_image_of_injective Finset.univ c.vertex_injective
  have hcard : (O ∪ C).card = (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_union_of_disjoint hdisj, hO, hC, hsize]
    simp
  have hall : O ∪ C = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    exact hcard.ge
  intro v hv
  have hmem : v ∈ O ∪ C := by rw [hall]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hmem with ho | hc
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ho
    have htie := model.owner_cycle_tie hnoBoundary j
    apply False.elim
    apply hv
    refine ⟨boundaryPoint (model.entryTurn j), htie.1, ?_⟩
    rw [← hj]
    exact htie.2.1
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    exact ⟨i, hi⟩

/-- The chosen nonzero-angle cycle is a bijection onto the same actual
non-boundary center labels. -/
noncomputable def CyclicBoundaryOwnerWalk.innerCycleEquiv
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
      (actualDirectedBoundary (innerVoronoiFaces centers)))
    (hsize : model.ownerEntrySequence.length + c.length = m)
    (hinner : ∀ i, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q) :
    Fin c.length ≃ {v : Fin m // ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q} :=
  Equiv.ofBijective (fun i => ⟨c.vertex i, hinner i⟩) ⟨
    fun _ _ h => c.vertex_injective (congrArg Subtype.val h),
    fun ⟨v, hv⟩ => by
      obtain ⟨i, hi⟩ := model.inner_cycle_covers_sites hnoBoundary c hsize hinner v hv
      exact ⟨i, Subtype.ext hi⟩⟩

/-- A fan pivot changes the start of the chosen ring, not its cyclic order. -/
theorem finCycle_eq_cycle_iteration {n : ℕ} (pivot i : Fin n) :
    finCycle pivot i = (finRotate n)^[i.val] pivot := by
  have := pivot.neZero
  apply Fin.ext
  rw [finCycle_apply, Fin.val_add, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  rw [Nat.add_comm]

export Geometry.UnitDiskVoronoi (actualInnerFaceState actualInnerFaceState_present actualInnerFaceState_unique actualInnerFaceState_of_face actualFaceFrame actualFaceFrame_binding actualFaceFrame_distinct actualFaceFrame_vertices actualFaceFrame_matches_slot actualFaceFrame_edges actualFaceFrame_edge_mem actualInnerFaceState_edge_match inner_face_unique_slot actualInnerSlotFace actualInnerSlotFace_spec actualInnerSlotsEquiv sum_actualInnerSlots actualInner_boundaryCoefficient actualInner_edgeMultiplicity actualInner_edgeMultiplicity_le_two actual_faces_signed_bounds actual_faces_signed_boundary actualInner_ringInput)

end DiskCovering.N16.Lower.Classification
