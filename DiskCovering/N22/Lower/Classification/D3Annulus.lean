module

public import DiskCovering.N22.Lower.Classification.OuterEarStructure

@[expose] public section

/-!
Semantic output type for the actual D3 annulus construction.  Its owner
labels are original unit-circle labels and its face entries are original
Voronoi faces.  The construction theorem is supplied separately by
`D3AnnulusConstruction`; this type alone is not a normalization theorem.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

structure D3Annulus where
  count : ℕ
  count_cases : count=13 ∨ count=14
  owner : Fin count → Fin D.B
  owner_injective : Function.Injective owner
  ear : Option (Fin D.B)
  count_ear : count+(if ear.isSome then 1 else 0)=D.B
  ear_iff : ∀ o,ear=some o ↔ D.OuterEar o
  owner_range : ∀ o,(∃ u,owner u=o) ↔ ear≠some o
  owner_successor : ∀ u,
    owner (finRotate count u)=
      if ear=some (D.boundary.next (owner u))
      then D.boundary.next (D.boundary.next (owner u))
      else D.boundary.next (owner u)
  supportIndex : Fin C.cycle.length → Fin count
  support_owner : ∀ i,owner (supportIndex i)=C.nextOwner i
  gap : Fin C.cycle.length → ℕ
  gap_le_two : ∀ i,gap i≤2
  support_successor : ∀ i,
    (finRotate count)^[gap i+1] (supportIndex (C.previous i))=supportIndex i
  gap_sum : (∑ i,(gap i+1))=count
  face : (i : Fin C.cycle.length) → Fin (gap i+1) → D.Face
  face_eq : ∀ i t,(face i t).val={C.cycle.vertex i,
    D.boundary.owner (owner ((finRotate count)^[t.val] (supportIndex (C.previous i)))),
    D.boundary.owner (owner ((finRotate count)^[t.val+1] (supportIndex (C.previous i))))}
  fan_support_only_endpoints : ∀ i (t:ℕ),t≤gap i+1 →
    owner ((finRotate count)^[t] (supportIndex (C.previous i)))∈C.supportOwners →
      t=0 ∨ t=gap i+1
  ear_location : ∀ o,ear=some o → ∃ i,
    gap i=0 ∧ C.previousOwner i=D.ownerPrevious o ∧ C.nextOwner i=D.boundary.next o

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
