module

public import DiskCovering.N16.Lower.Classification.BoundaryAnchors
public import DiskCovering.N16.Lower.Classification.RotateConfiguration
public import DiskCovering.N16.Lower.Classification.Graph

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N16.Root

/-- Rotation preserves the covering and the private points of the very same
subcover used to form the boundary anchors. -/
theorem CyclicBoundaryOwnerWalk.normalized_cover_and_private
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    covers m (normalizedCoverCenters model) r ∧
      PrivateWitnesses (normalizedCoverCenters model) r ∧
      (∀ i, inUnitDisk (normalizedCoverCenters model i)) ∧
      Function.Injective (normalizedCoverCenters model) := by
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hcover := rotatePoint_covers turn centers model.cover
  have hprivate := rotatePoint_private_witnesses turn centers model.private_witnesses
  refine ⟨?_, ?_, ?_, ?_⟩
  · change covers m (fun j => rotatePoint turn (centers j)) r
    exact hcover
  · change PrivateWitnesses (fun j => rotatePoint turn (centers j)) r
    exact hprivate
  · intro i
    change inUnitDisk (rotatePoint turn (centers i))
    exact (rotatePoint_inUnitDisk turn (centers i)).mpr (model.centers_in_disk i)
  · intro i j heq
    apply model.centers_injective
    apply rotatePoint_injective turn
    exact heq

/-- The anchor-owner array uses distinct actual centers and is suitable for
the independent small-cycle statement. -/
theorem CyclicBoundaryOwnerWalk.anchorOwner_injective
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    Function.Injective model.anchorOwner := by
  intro i j heq
  have hcenters := model.normalized_cover_and_private.2.2.2
  have hsite : model.boundaryCycleSiteIndex (model.nextEntryIndex i) =
      model.boundaryCycleSiteIndex (model.nextEntryIndex j) := by
    apply hcenters
    simpa [anchorOwner, model.boundaryCycleSite_eq_normalized_site] using heq
  have hnext := model.boundaryCycleSiteIndex_injective hsite
  have hprev := congrArg model.previousEntryIndex hnext
  simpa [model.previousEntryIndex_nextEntryIndex] using hprev

/-- The same rotation preserves every general-position hypothesis used by
the actual Voronoi face extraction. -/
theorem CyclicBoundaryOwnerWalk.normalized_general_position
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (normalizedCoverCenters model i)
        (normalizedCoverCenters model j) (normalizedCoverCenters model k) ≠ 0) ∧
    (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (normalizedCoverCenters model i) (normalizedCoverCenters model j)
        (normalizedCoverCenters model k) (normalizedCoverCenters model l)) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (normalizedCoverCenters model i)
        (normalizedCoverCenters model j) (normalizedCoverCenters model k)) := by
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  exact ⟨rotatePoint_noThree turn centers hnoThree,
    rotatePoint_noFour turn centers hnoFour,
    rotatePoint_noBoundary turn centers hnoBoundary⟩

end DiskCovering.N16.Lower.Classification
