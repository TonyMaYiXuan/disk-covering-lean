module

public import DiskCovering.N16.Lower.Classification.ActualLinksOrdered
public import DiskCovering.N16.Lower.Classification.CanonicalLinkMembers
public import DiskCovering.N16.Lower.Classification.CanonicalLinkReindex
public import DiskCovering.N16.Lower.Classification.AlignedRawOwners
public import DiskCovering.N16.Lower.Classification.AlignedBoundaryNeighbors

@[expose] public section

/-! The genuine raw Voronoi links, transported to the same aligned site
labels and canonical face list used by `TwoCoreInput`. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The complete link fields, independent of the other two-core fields. -/
structure CanonicalLinks (B : ℕ) (hB : B ≤ 16) (faces : List Face) where
  link : Fin 16 → List (Fin 16)
  nodup : ∀ v, (link v).Nodup
  nonempty : ∀ v, link v ≠ []
  boundary_length : ∀ v : Fin 16, v.val < B → 2 ≤ (link v).length
  inner_length : ∀ v : Fin 16, B ≤ v.val → 3 ≤ (link v).length
  members : ∀ v j : Fin 16, j ∈ link v ↔
    j ≠ v ∧ ∃ f ∈ faces, v.val ∈ faceVertices f ∧ j.val ∈ faceVertices f
  faces_eq : ∀ v : Fin 16,
    ((faces.filter (fun f => decide (v.val ∈ faceVertices f))).map faceVertices).toFinset =
      ((linkPairs B v (link v)).map
        (fun ab => ({v.val,ab.1.val,ab.2.val} : Finset ℕ))).toFinset
  endpoints : ∀ (v : Fin 16) (hv : v.val < B),
    let previous : Fin 16 :=
      ⟨(v.val+B-1)%B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩
    let following : Fin 16 :=
      ⟨(v.val+1)%B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩
    ((link v).head? = some previous ∧ (link v).getLast? = some following) ∨
      ((link v).head? = some following ∧ (link v).getLast? = some previous)

private structure RawOrderedLink {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hB : model.ownerEntrySequence.length ≤ 16) (v : Fin 16) where
  xs : List {x : Fin 16 // (actualLinkSkeleton centers).Adj (e v) x}
  nodup : xs.Nodup
  boundary_length : v.val < model.ownerEntrySequence.length → 2 ≤ xs.length
  inner_length : model.ownerEntrySequence.length ≤ v.val → 3 ≤ xs.length
  all_neighbors : ∀ x, x ∈ xs
  faces_eq : (voronoiFaces centers).filter (fun s => e v ∈ s) =
    ((if model.ownerEntrySequence.length ≤ v.val then Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs
      else xs.zip xs.tail).map (fun ab => ({e v,ab.1.val,ab.2.val} : Finset (Fin 16)))).toFinset
  head : ∀ hv : v.val < model.ownerEntrySequence.length,
    xs.head?.map Subtype.val = some (e ⟨(v.val+model.ownerEntrySequence.length-1)%
      model.ownerEntrySequence.length,
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩)
  last : ∀ hv : v.val < model.ownerEntrySequence.length,
    xs.getLast?.map Subtype.val = some (e ⟨(v.val+1)%model.ownerEntrySequence.length,
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩)

private theorem CyclicBoundaryOwnerWalk.raw_ordered_link_aligned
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
    (v : Fin 16) : Nonempty (RawOrderedLink model e hB v) := by
  classical
  let B := model.ownerEntrySequence.length
  by_cases hv : v.val < B
  · let i : Fin B := ⟨v.val, hv⟩
    have hslot : (⟨i.val, lt_of_lt_of_le i.isLt hB⟩ : Fin 16) = v := Fin.ext rfl
    have howner : model.boundaryCycleSiteIndex (model.nextEntryIndex i) = e v := by
      apply model.normalized_cover_and_private.2.2.2
      have h := (hfirst i).trans (model.anchorOwner_eq_center i)
      rw [hslot] at h
      exact h.symm
    have hraw := model.actualLink_ordered_boundary hnoThree hnoFour hnoBoundary
      (model.nextEntryIndex i)
    rw [howner] at hraw
    obtain ⟨xs, hnd, hlen, hhead, hlast, hall, hfaces⟩ := hraw
    have hneighbors := model.aligned_boundary_neighbors e hB hfirst i
    have hprev : model.boundaryCycleSiteIndex
        (model.previousEntryIndex (model.nextEntryIndex i)) =
      e ⟨(v.val+B-1)%B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩ := by
      rw [model.previousEntryIndex_nextEntryIndex]
      exact hneighbors.1.symm
    have hnext : model.boundaryCycleSiteIndex
        (model.nextEntryIndex (model.nextEntryIndex i)) =
      e ⟨(v.val+1)%B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hB⟩ := hneighbors.2.symm
    refine ⟨{
      xs := xs
      nodup := hnd
      boundary_length := fun _ => hlen
      inner_length := by intro h; omega
      all_neighbors := hall
      faces_eq := ?_
      head := ?_
      last := ?_
    }⟩
    · simpa [B, show ¬ B ≤ v.val by omega] using hfaces
    · intro _
      rw [hprev] at hhead
      exact hhead
    · intro _
      rw [hnext] at hlast
      exact hlast
  · have hge : B ≤ v.val := by omega
    have hinternal : ∀ i : Fin B, e v ≠ model.boundaryCycleSiteIndex i := by
      intro j heq
      have htie := model.owner_cycle_tie hnoBoundary j
      have hcontact : ∃ p, sqNorm p = 1 ∧ VoronoiCell centers (e v) p := by
        refine ⟨boundaryPoint (model.entryTurn j), htie.1, ?_⟩
        rw [heq]
        exact htie.2.1
      have hlt := (model.raw_boundary_owner_iff_aligned e hnoBoundary hB hfirst v).mp hcontact
      omega
    obtain ⟨xs, hnd, hlen, hall, hfaces⟩ :=
      model.actualLink_ordered_interior hnoThree hnoFour hnoBoundary (e v) hinternal
    refine ⟨{
      xs := xs
      nodup := hnd
      boundary_length := by intro h; omega
      inner_length := fun _ => hlen
      all_neighbors := hall
      faces_eq := ?_
      head := by intro h; omega
      last := by intro h; omega
    }⟩
    simpa [B, hge] using hfaces

/-- All ordered link fields follow from the actual Voronoi geometry and are
bound to its anchor-aligned centers and canonical sorted face rows. -/
theorem CyclicBoundaryOwnerWalk.canonical_links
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
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i) :
    Nonempty (CanonicalLinks model.ownerEntrySequence.length hB
      (canonicalFaces (fun i => normalizedCoverCenters model (e i)))) := by
  classical
  let data : ∀ v : Fin 16, RawOrderedLink model e hB v := fun v =>
    Classical.choice (model.raw_ordered_link_aligned e hnoThree hnoFour hnoBoundary hB hfirst v)
  let link : Fin 16 → List (Fin 16) := fun v => (data v).xs.map (fun x => e.symm x.val)
  refine ⟨{
    link := link
    nodup := ?_
    nonempty := ?_
    boundary_length := ?_
    inner_length := ?_
    members := ?_
    faces_eq := ?_
    endpoints := ?_
  }⟩
  · intro v
    apply (data v).nodup.map_on
    intro x _ y _ heq
    apply Subtype.ext
    exact e.symm.injective heq
  · intro v hempty
    by_cases hv : v.val < model.ownerEntrySequence.length
    · have hlen := (data v).boundary_length hv
      have hlen' : 2 ≤ (link v).length := by simpa [link] using hlen
      rw [hempty] at hlen'
      simp at hlen'
    · have hlen := (data v).inner_length (by omega)
      have hlen' : 3 ≤ (link v).length := by simpa [link] using hlen
      rw [hempty] at hlen'
      simp at hlen'
  · intro v hv
    simpa [link] using (data v).boundary_length hv
  · intro v hv
    simpa [link] using (data v).inner_length hv
  · intro v j
    exact model.canonical_link_members_reindex e hnoThree hnoFour hnoBoundary v
      (fun x => (actualLinkSkeleton centers).Adj (e v) x) (data v).xs
      (data v).all_neighbors (model.actualLink_neighbor_iff hnoThree hnoFour hnoBoundary (e v)) j
  · intro v
    exact model.canonical_link_faces_reindex e hnoThree hnoFour hnoBoundary v
      (data v).xs Subtype.val (data v).faces_eq
  · intro v hv
    left
    constructor
    · have h := congrArg (Option.map e.symm) ((data v).head hv)
      change ((data v).xs.map (fun x => e.symm x.val)).head? = _
      rw [List.head?_map]
      simpa only [Option.map_map, Function.comp_def, Option.map_some,
        Equiv.symm_apply_apply] using h
    · have h := congrArg (Option.map e.symm) ((data v).last hv)
      change ((data v).xs.map (fun x => e.symm x.val)).getLast? = _
      rw [List.getLast?_map]
      simpa only [Option.map_map, Function.comp_def, Option.map_some,
        Equiv.symm_apply_apply] using h

end
end DiskCovering.N16.Lower.Classification
