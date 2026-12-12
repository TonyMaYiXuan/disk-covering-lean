module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.N16.Lower.Classification.ActualLinkDegrees

@[expose] public section

/-! Ordered actual links, with the original face identities retained. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteLinkOrder
open scoped Classical

noncomputable section

variable {m : ℕ} {r : ℝ} {centers : Fin m → Point}
variable (model : CyclicBoundaryOwnerWalk m r centers)
variable (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
  SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
variable (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
  ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
variable (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
  ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))

include hnoThree hnoFour hnoBoundary

/-- An actual boundary owner's link is a path between the previous and
next actual owners; its consecutive pairs are exactly its actual faces. -/
theorem CyclicBoundaryOwnerWalk.actualLink_ordered_boundary
    (i : Fin model.ownerEntrySequence.length) :
    let v := model.boundaryCycleSiteIndex i
    ∃ xs : List {x : Fin m // (actualLinkSkeleton centers).Adj v x},
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head?.map Subtype.val = some (model.boundaryCycleSiteIndex (model.previousEntryIndex i)) ∧
      xs.getLast?.map Subtype.val = some (model.boundaryCycleSiteIndex (model.nextEntryIndex i)) ∧
      (∀ x, x ∈ xs) ∧
      (voronoiFaces centers).filter (fun s => v ∈ s) =
        ((xs.zip xs.tail).map (fun ab => ({v,ab.1.val,ab.2.val} : Finset (Fin m)))).toFinset := by
  classical
  let v := model.boundaryCycleSiteIndex i
  let prev := model.boundaryCycleSiteIndex (model.previousEntryIndex i)
  let next := model.boundaryCycleSiteIndex (model.nextEntryIndex i)
  let tri : VoronoiFace centers → Triangle (Fin m) := fun f => f.linkTriangle
  let G := actualLinkSkeleton centers
  have hvalid : ∀ f, (tri f).Valid G := fun f => f.linkTriangle_valid hnoThree
  have hprev : G.Adj v prev := by
    have h : G.Adj prev (model.boundaryCycleSiteIndex
        (model.nextEntryIndex (model.previousEntryIndex i))) :=
      model.boundaryCycleIndex_step_edge (model.previousEntryIndex i)
    rw [model.nextEntryIndex_previousEntryIndex] at h
    exact h.symm
  have hnext : G.Adj v next := model.boundaryCycleIndex_step_edge i
  let a : {x // G.Adj v x} := ⟨prev,hprev⟩
  let b : {x // G.Adj v x} := ⟨next,hnext⟩
  let L := activeLinkGraph tri G v
  have hab : a ≠ b := by
    intro h
    exact model.actualLink_previous_ne_following i (congrArg Subtype.val h)
  have hdegree (x : {x // G.Adj v x}) : L.degree x =
      if ({v,x.val} : Finset (Fin m)) ∈ model.boundaryEdges then 1 else 2 :=
    model.actualLink_active_degree hnoThree hnoFour hnoBoundary v x
  have ha : L.degree a = 1 := by
    have hbnd := (model.actualLink_boundary_neighbors i prev hprev.ne.symm).mpr (Or.inl rfl)
    simpa [hdegree a, hbnd]
  have hb : L.degree b = 1 := by
    have hbnd := (model.actualLink_boundary_neighbors i next hnext.ne.symm).mpr (Or.inr rfl)
    simpa [hdegree b, hbnd]
  have hinner : ∀ x, x ≠ a → x ≠ b → L.degree x = 2 := by
    intro x hxa hxb
    have hbnd : ({v,x.val} : Finset (Fin m)) ∉ model.boundaryEdges := by
      intro h
      rcases (model.actualLink_boundary_neighbors i x.val x.property.ne.symm).mp h with h | h
      · exact hxa (Subtype.ext h)
      · exact hxb (Subtype.ext h)
    simp [hdegree x, hbnd]
  have hconn : L.Connected := model.actualLink_active_connected hnoThree hnoFour hnoBoundary v
  obtain ⟨xs,hnd,hlen,hfirst,hlast,hall,hedges⟩ :=
    exists_ordered_path_of_endpoint_degrees L a b hab hconn ha hb hinner
  refine ⟨xs,hnd,hlen,?_,?_,hall,?_⟩
  · simp [hfirst,a,prev]
  · simp [hlast,b,next]
  have hfaces := incident_faces_eq_link_pairs tri G v hvalid (xs.zip xs.tail) hedges
  rw [actualLink_incident_face_vertices] at hfaces
  exact hfaces

/-- An actual interior site's link is one cycle, with all and only actual
incident faces represented by consecutive pairs including the closing pair. -/
theorem CyclicBoundaryOwnerWalk.actualLink_ordered_interior
    (v : Fin m) (hinternal : ∀ i, v ≠ model.boundaryCycleSiteIndex i) :
    ∃ xs : List {x : Fin m // (actualLinkSkeleton centers).Adj v x},
      xs.Nodup ∧ 3 ≤ xs.length ∧ (∀ x, x ∈ xs) ∧
      (voronoiFaces centers).filter (fun s => v ∈ s) =
        ((cyclePairs xs).map (fun ab => ({v,ab.1.val,ab.2.val} : Finset (Fin m)))).toFinset := by
  classical
  let tri : VoronoiFace centers → Triangle (Fin m) := fun f => f.linkTriangle
  let G := actualLinkSkeleton centers
  let L := activeLinkGraph tri G v
  have hvalid : ∀ f, (tri f).Valid G := fun f => f.linkTriangle_valid hnoThree
  have hdegree (x : {x // G.Adj v x}) : L.degree x = 2 := by
    have h := model.actualLink_active_degree hnoThree hnoFour hnoBoundary v x
    have hbnd := model.actualLink_internal_no_boundary v x.val hinternal
    simpa [hbnd] using h
  have hconn : L.Connected := model.actualLink_active_connected hnoThree hnoFour hnoBoundary v
  obtain ⟨xs,hnd,hlen,hall,hedges⟩ := exists_ordered_cycle_of_degree_two L hconn hdegree
  refine ⟨xs,hnd,hlen,hall,?_⟩
  have hfaces := incident_faces_eq_link_pairs tri G v hvalid (cyclePairs xs) hedges
  rw [actualLink_incident_face_vertices] at hfaces
  exact hfaces

end
end DiskCovering.N16.Lower.Classification
