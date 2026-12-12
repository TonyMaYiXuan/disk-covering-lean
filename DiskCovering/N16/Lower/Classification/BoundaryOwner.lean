module

public import DiskCovering.N16.Lower.Classification.BoundaryIncidence
public import DiskCovering.N16.Lower.Classification.PairBoundaryCount

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- Each entry in the simple owner cycle has its actual common boundary
point, with the old and new sites both owning that point. -/
theorem CyclicBoundaryOwnerWalk.owner_cycle_tie
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (a : Fin model.ownerEntrySequence.length) :
    let p := boundaryPoint (model.entryTurn a)
    sqNorm p = 1 ∧ VoronoiCell centers (model.boundaryCycleSiteIndex a) p ∧
      VoronoiCell centers (model.boundaryCycleSiteIndex (model.nextEntryIndex a)) p := by
  let entry := model.ownerEntrySequence.get a
  have hentry : entry ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem entry).mp (List.get_mem _ a)
  have htie := model.ownerEntry_is_boundary_tie hnoBoundary entry hentry
  have hunit := boundaryTiePoints_unit htie
  obtain ⟨q, hqinside, hqold, hqnew, hsegment,
    lo, hi, hloOld, hloNew, hhiOld, hhiNew, hend⟩ :=
      model.owner_entry_has_interior_shared_segment hnoBoundary entry hentry
  have hpointOld : VoronoiCell centers (model.gapOwner (model.previousGap entry))
      (boundaryPoint (model.cuts.get ⟨entry.val, by
        have h := entry.isLt; omega⟩)) := by
    rcases hend with h | h
    · rw [h]
      exact hloOld
    · rw [h]
      exact hhiOld
  have hpointNew : VoronoiCell centers (model.gapOwner entry)
      (boundaryPoint (model.cuts.get ⟨entry.val, by
        have h := entry.isLt; omega⟩)) := by
    rcases hend with h | h
    · rw [h]
      exact hloNew
    · rw [h]
      exact hhiNew
  have hold : model.boundaryCycleSiteIndex a = model.gapOwner (model.previousGap entry) := by
    simpa [CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex,
      CyclicBoundaryOwnerWalk.entryOwner, entry] using
      (model.ownerEntrySequence_previous_owner a).symm
  have hnew : model.boundaryCycleSiteIndex (model.nextEntryIndex a) = model.gapOwner entry := by
    simp [CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex,
      CyclicBoundaryOwnerWalk.entryOwner, entry,
      model.previousEntryIndex_nextEntryIndex]
  refine ⟨?_, ?_, ?_⟩
  · simpa [CyclicBoundaryOwnerWalk.entryTurn, entry] using hunit
  · rw [hold]
    simpa [CyclicBoundaryOwnerWalk.entryTurn, entry] using hpointOld
  · rw [hnew]
    simpa [CyclicBoundaryOwnerWalk.entryTurn, entry] using hpointNew

/-- Every boundary tie of a specified pair is exactly one edge and point of
the actual owner cycle. -/
theorem CyclicBoundaryOwnerWalk.boundary_pair_is_cycle_edge
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    ∃ a : Fin model.ownerEntrySequence.length,
      ({i, j} : Finset (Fin m)) =
        {model.boundaryCycleSiteIndex a,
          model.boundaryCycleSiteIndex (model.nextEntryIndex a)} ∧
      p = boundaryPoint (model.entryTurn a) := by
  classical
  have htie : p ∈ boundaryTiePoints centers := by
    apply Set.mem_iUnion.mpr
    exact ⟨(i, j), hij, hpunit, hpi, hpj⟩
  obtain ⟨entry, hentry, hpoint⟩ := model.boundary_tie_is_owner_entry hnoBoundary htie
  have hentrySeq : entry ∈ model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem entry).mpr hentry
  obtain ⟨a, ha⟩ := (List.exists_mem_iff_get
    (p := fun x : Fin (model.cuts.length-1) => x = entry)).mp ⟨entry, hentrySeq, rfl⟩
  have hpoint' : boundaryPoint (model.entryTurn a) = p := by
    change model.ownerEntrySequence.get a = entry at ha
    unfold CyclicBoundaryOwnerWalk.entryTurn
    have hval : (model.ownerEntrySequence.get a).val = entry.val :=
      congrArg (fun t : Fin (model.cuts.length - 1) => t.val) ha
    have hidx : (⟨(model.ownerEntrySequence.get a).val, by
        have h := (model.ownerEntrySequence.get a).isLt; omega⟩ : Fin model.cuts.length) =
        ⟨entry.val, by have h := entry.isLt; omega⟩ := Fin.ext hval
    rw [hidx]
    exact hpoint
  have hcycle := model.owner_cycle_tie hnoBoundary a
  have hold : VoronoiCell centers (model.boundaryCycleSiteIndex a) p := by
    rw [← hpoint']
    exact hcycle.2.1
  have hnew : VoronoiCell centers
      (model.boundaryCycleSiteIndex (model.nextEntryIndex a)) p := by
    rw [← hpoint']
    exact hcycle.2.2
  have howners : ∀ l, VoronoiCell centers l p → l = i ∨ l = j := by
    intro l hl
    by_cases hli : l = i
    · exact Or.inl hli
    by_cases hlj : l = j
    · exact Or.inr hlj
    exact False.elim (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
      centers hnoBoundary hpunit hij (Ne.symm hlj) (Ne.symm hli) hpi hpj hl)
  let old := model.boundaryCycleSiteIndex a
  let new := model.boundaryCycleSiteIndex (model.nextEntryIndex a)
  have holdnew : old ≠ new := (model.boundaryCycleIndex_step_edge a).1
  have hpair : ({i,j} : Finset (Fin m)) = {old,new} := by
    rcases howners old hold with hoi | hoj <;> rcases howners new hnew with hni | hnj
    · exact False.elim (holdnew (hoi.trans hni.symm))
    · simp [hoi, hnj]
    · simp [hoj, hni, Finset.pair_comm]
    · exact False.elim (holdnew (hoj.trans hnj.symm))
  exact ⟨a, hpair, hpoint'.symm⟩

end DiskCovering.N16.Lower.Classification
