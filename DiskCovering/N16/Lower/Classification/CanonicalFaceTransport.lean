module

public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding
public import DiskCovering.N16.Lower.Classification.FaceReindex
public import DiskCovering.N16.Lower.Classification.BoundaryEdgeReindex

@[expose] public section

/-! Connect the canonical face rows of the anchor-aligned sites to actual
Euler and boundary incidence of the original Voronoi model. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem CyclicBoundaryOwnerWalk.canonical_face_euler
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (canonicalFaces (fun i => normalizedCoverCenters model (e i))).length +
      model.ownerEntrySequence.length + 2 = 32 := by
  let c := fun i => normalizedCoverCenters model (e i)
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
  have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (c i) (c j) (c k) ≠ 0 := by
    intro i j k hij hjk hik
    exact hdata.2.2.2.no_three i j k hij hjk hik
  have hcard : (voronoiFaces c).card = (voronoiFaces centers).card := by
    change (voronoiFaces (fun j => rotatePoint turn (centers (e j)))).card = _
    exact voronoiFaces_rotate_reindex_card centers turn e
  rw [canonicalFaces_length_eq_actual hnThree, hcard]
  simpa using model.actual_face_euler hnoThree hnoFour hnoBoundary

theorem CyclicBoundaryOwnerWalk.canonical_boundary_edge_once
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (a b : Fin 16) (hb : IsBoundaryEdge model.ownerEntrySequence.length a.val b.val) :
    edgeCount (canonicalFaces (fun i => normalizedCoverCenters model (e i))) a.val b.val = 1 := by
  let c := fun i => normalizedCoverCenters model (e i)
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
  have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (c i) (c j) (c k) ≠ 0 := by
    intro i j k hij hjk hik
    exact hdata.2.2.2.no_three i j k hij hjk hik
  have hbraw := (model.reindexed_boundary_edge_iff e hB hfirst a b).mp hb
  have hne : a ≠ b := by
    intro heq
    subst b
    have hedge := model.boundaryEdges_subset_voronoiEdges hbraw
    have hcard := ((mem_voronoiEdges_iff centers _).mp hedge).1
    simp at hcard
  have hrawne : e a ≠ e b := e.injective.ne hne
  obtain ⟨p, hp, hi, hj⟩ := (model.pair_mem_boundaryEdges_iff hnoBoundary hrawne).mp hbraw
  have hone := model.boundary_pair_faces_eq_one hnoThree hnoFour hnoBoundary hrawne hp hi hj
  have hpair : (voronoiPairFaces c a b).card = (voronoiPairFaces centers (e a) (e b)).card := by
    change (voronoiPairFaces (fun j => rotatePoint turn (centers (e j))) a b).card = _
    exact voronoiPairFaces_rotate_reindex_card centers turn e a b
  rw [canonicalFaces_edgeCount hnThree a b hne, hpair]
  exact hone

theorem CyclicBoundaryOwnerWalk.canonical_other_edge_zero_or_two
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (a b : Fin 16) (hb : ¬ IsBoundaryEdge model.ownerEntrySequence.length a.val b.val) :
    edgeCount (canonicalFaces (fun i => normalizedCoverCenters model (e i))) a.val b.val = 0 ∨
      edgeCount (canonicalFaces (fun i => normalizedCoverCenters model (e i))) a.val b.val = 2 := by
  classical
  by_cases hne : a ≠ b
  · let c := fun i => normalizedCoverCenters model (e i)
    let turn := -(model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
    have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
    have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        SitePerturbationCurve.orientation (c i) (c j) (c k) ≠ 0 := by
      intro i j k hij hjk hik
      exact hdata.2.2.2.no_three i j k hij hjk hik
    have hrawne : e a ≠ e b := e.injective.ne hne
    have hpair : (voronoiPairFaces c a b).card = (voronoiPairFaces centers (e a) (e b)).card := by
      change (voronoiPairFaces (fun j => rotatePoint turn (centers (e j))) a b).card = _
      exact voronoiPairFaces_rotate_reindex_card centers turn e a b
    have heq : edgeCount (canonicalFaces c) a.val b.val =
        (voronoiPairFaces centers (e a) (e b)).card :=
      (canonicalFaces_edgeCount hnThree a b hne).trans hpair
    by_cases hzero : (voronoiPairFaces centers (e a) (e b)).card = 0
    · exact Or.inl (heq.trans hzero)
    · have hpositive : 0 < (voronoiPairFaces centers (e a) (e b)).card := Nat.pos_of_ne_zero hzero
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpositive
      have hs' : s ∈ voronoiFaces centers ∧ e a ∈ s ∧ e b ∈ s := by
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
      let f : VoronoiFace centers := ⟨s, hs'.1⟩
      have hcommon : ∃ p, VoronoiCell centers (e a) p ∧ VoronoiCell centers (e b) p :=
        ⟨f.witness, f.witness_mem hnoThree (e a) hs'.2.1,
          f.witness_mem hnoThree (e b) hs'.2.2⟩
      have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers (e a) p ∧ VoronoiCell centers (e b) p) := by
        intro p hp hcells
        apply hb
        apply (model.reindexed_boundary_edge_iff e hB hfirst a b).mpr
        exact (model.pair_mem_boundaryEdges_iff hnoBoundary hrawne).mpr ⟨p, hp, hcells⟩
      have htwo := pair_faces_eq_two_of_no_boundary centers model.centers_injective
        model.centers_in_disk hnoThree hnoFour hnoBoundary hrawne hcommon hnot
      exact Or.inr (heq.trans htwo)
  · have heq : a = b := not_ne_iff.mp hne
    subst b
    left
    simp [edgeCount]

end
end DiskCovering.N16.Lower.Classification
